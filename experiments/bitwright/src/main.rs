//! One process per pair, one NativeProver call per process. Input comes
//! from compare.py. A failed conversion or wrong spot value is a hard error.
use bitwright::mba::{EquivalenceProver, MOp, MbaBudget, MbaExpr, NativeProver, Verdict};
use bitwright::{BitVec, Width};
use std::io::{self, Read};
use std::str::SplitWhitespace;
use std::time::Instant;

fn number<T: std::str::FromStr>(it: &mut SplitWhitespace<'_>) -> T {
    it.next().unwrap().parse().ok().expect("number")
}

fn word(width: Width, x: u64) -> BitVec {
    BitVec::wrapping_from_u64(width, x)
}

fn decode(width: Width, it: &mut SplitWhitespace<'_>, vars: usize) -> MbaExpr {
    let mut e = MbaExpr::new(vec![width; vars]);
    for k in 0..number::<u32>(it) {
        let op = match it.next().unwrap() {
            "VAR" => MOp::Var(number(it)),
            "CONST" => MOp::Const(word(width, number(it))),
            "NEG" => MOp::Neg,
            "NOT" => MOp::Not,
            "ADD" => MOp::Add,
            "SUB" => MOp::Sub,
            "MUL" => MOp::Mul,
            "AND" => MOp::And,
            "OR" => MOp::Or,
            "XOR" => MOp::Xor,
            "SHL" => MOp::Shl(number(it)),
            "LSHR" => MOp::LShr(number(it)),
            _ => panic!("unsupported operator"),
        };
        let args: Vec<u32> = (0..op.arity()).map(|_| number(it)).collect();
        assert_eq!(e.push(op, &args).unwrap(), k);
    }
    e
}

fn main() {
    // Optional scalar width for the LLVM study. The historical protocol
    // passes no arguments and keeps its original 64-bit interpretation.
    let width = match std::env::args().nth(1) {
        Some(n) => Width::new(n.parse().expect("integer bit width")).unwrap(),
        None => Width::W64,
    };
    let mut line = String::new();
    io::stdin().read_to_string(&mut line).unwrap();
    let mut it = line.split_whitespace();
    let steps: u64 = number(&mut it);
    let n: usize = number(&mut it);
    let a = decode(width, &mut it, n);
    let b = decode(width, &mut it, n);
    for _ in 0..number::<u32>(&mut it) {
        let values: Vec<BitVec> = (0..n).map(|_| word(width, number(&mut it))).collect();
        for expr in [&a, &b] {
            let expected: u64 = number(&mut it);
            assert_eq!(expr.eval(&values).unwrap().to_u64(), Some(expected));
        }
    }
    assert!(it.next().is_none());
    let prover = NativeProver::new();
    let budget = MbaBudget::default().with_steps(steps);
    let t = Instant::now();
    let verdict = prover.prove_equal(&a, &b, &budget);
    let micros = t.elapsed().as_micros();
    let s = prover.stats();
    assert_eq!(s.internal, 0);
    assert_eq!(s.calls, 1);
    let code = if verdict == Verdict::Proved {
        1
    } else if verdict == Verdict::Refuted {
        -1
    } else {
        0
    };
    println!("{} {} {} {}", code, micros, s.carries, s.over_budget);
}
