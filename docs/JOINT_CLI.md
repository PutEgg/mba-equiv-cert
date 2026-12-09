# Joint Non-SMT Certified Verifier CLI (`scripts/joint_cli.py`)

Single-threaded JSONL interface (timing includes parsing, 10s default budget):

```bash
echo '{"qid":"q1","obf":"(x^y)+2*(x&y)","out":"x+y","width":64}' \
  | .venv/bin/python scripts/joint_cli.py --cert-dir /tmp/certs --verify-certs
```

Output adds `stage`, `cert_type`, and `cert_path` (plus verified `counterexample` on `REFUTED`).
Standalone zero-prover-import verifier: `.venv/bin/python -m src.cert_verify.verify_cert --obf ... --out ... --width 64 --cert <path>`.
