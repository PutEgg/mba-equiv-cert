# Command-Line Interface (`scripts/mba_equiv_cli.py`)

`scripts/mba_equiv_cli.py` provides three subcommands for non-SMT certified Mixed Boolean-Arithmetic (MBA) equivalence checking and independent certificate verification:

1. `prove` — prove or refute equivalence of one `(obf, out)` expression pair.
2. `verify-cert` — independently verify a proof certificate using the zero-dependency single-file TCB (`tools/verify_cert_standalone.py`).
3. `batch` — process a JSONL stream/file of expression pairs using process-group hard-kill (`start_new_session=True`, `SIGKILL`) and `4 GiB` virtual-memory (`RLIMIT_AS`) worker isolation.

---

## 1. Verdict Contract & Exit Codes

In default certified mode, every query produces **exactly one of three verdicts**:

| Verdict | Guarantee | Required Payload Field | `prove` Exit Code |
|---|---|---|---|
| `PROVED_EQUAL` | Both `obf` and `out` are accepted by `parse_standalone(expr, w)`, and `obf == out (mod 2^w)` for all `w`-bit inputs; in default mode, backed by a certificate checked by the standalone Python TCB (`"certified": true`). Under `--no-verify-cert(s)`, no certificate is verified in this run so `PROVED_EQUAL` always sets `"certified": false`; under `--allow-uncertified`, `PROVED_EQUAL` from an uncertified fallback stage carries no certificate and sets `"certified": false`, whereas `PROVED_EQUAL` from a certified stage is still verified as usual and sets `"certified": true` (unless `--no-verify-cert(s)` is also passed); each output record's own `"certified"` field is authoritative | `certified` (`true` iff a certified stage emitted a certificate that was verified by `tools/verify_cert_standalone.py` in this run), `cert_verified`, `cert_type`, `cert_sha256` (plus `cert_path` with `--cert-out` or `certificate` with `--inline-cert`) | `0` |
| `REFUTED` | `obf != out (mod 2^w)` at a concrete input assignment confirmed on the original pair by the reference modular evaluator | `counterexample` (`{var_name: int_value, ...}`) | `10` |
| `UNKNOWN` | Neither proved equal nor refuted within resource/fragment bounds | `reason` (non-empty string, e.g. `timeout`, `unproved`, `uncertified_stage:...`, `outside_certificate_language:...`, `prover_internal_error:...`, `worker_died:signal_<N>`, `worker_died:exit_<code>`, `worker_died:killed_by_parent_after_eof`, `worker_died:status_unavailable`) | `20` |

### Summary of Exit Codes Across Subcommands

| Subcommand | Exit `0` | Exit `1` | Exit `2` | Exit `10` | Exit `20` |
|---|---|---|---|---|---|
| `prove` | `PROVED_EQUAL` | — | CLI / I/O error | `REFUTED` | `UNKNOWN` |
| `verify-cert` | Certificate valid (`ok: true`) | Certificate rejected (`ok: false`) | CLI / argument error | — | — |
| `batch` | Batch completed cleanly (`0` checker rejections on emitted certificates) | Certificate self-check rejected an emitted certificate on `>= 1` valid-language row | CLI / malformed JSONL / I/O error | — | — |

### 1.1 Mandatory Certificate-Language Gate and Non-Default Switches

Before `prove` or `batch` reports `PROVED_EQUAL` under **any** switch combination (including `--no-verify-cert` / `--no-verify-certs` and `--allow-uncertified`), both `obf` and `out` MUST be accepted by `parse_standalone(expr, w)` from `tools/verify_cert_standalone.py`. If either expression is rejected by `parse_standalone`, the CLI immediately returns `UNKNOWN` (`exit 20` on `prove`, `exit 0` on `batch`) with `"reason": "outside_certificate_language:<parser_error>"`, `"cert_verified": null`, and no `"cert_error"` field.

Consequences of this gate:
1. **Expressions outside the standalone parser grammar never return `PROVED_EQUAL`**: While `parse_standalone` lexes and parses `>>`, `//`, and `%` (so uncertified fallback stages can still process valid-syntax shifts/divisions when `--allow-uncertified` is passed), it rejects left shifts with shift count outside `[0, 2^w - 1]`, non-constant left shifts (`x << y`), bit-widths above `4096`, integer literals exceeding `4096` digits, and any whitespace other than ASCII space, tab, `\n`, or `\r` (as well as a leading UTF-8 BOM). Non-constant left shifts (`x << y`) are routed by the dispatcher to the symbolic fallback stage (which itself requires constant shift counts and returns `UNKNOWN` with `"reason": "shl_nonconst"`), and the `parse_standalone` gate ensures the CLI never reports `PROVED_EQUAL` on them under any flag setting.
2. **Execution order and reason string for out-of-range constant shifts**: The prover runs first (`prove_joint_pair(..., emit_cert=True)`) and may construct a certificate object in memory; when the prover returns `PROVED_EQUAL`, the `parse_standalone` gate runs before writing or checking that certificate. When the gate fails (for example on `x << (15 + 1)` vs `0` at `w = 4`), the certificate is not written out (`--cert-out` writes no file and `--inline-cert` embeds no object), the standalone checker is not called, and the CLI returns `UNKNOWN` with `"reason": "outside_certificate_language:..."` (`"cert_verified": null`) rather than `"cert_verification_failed:..."`.
3. **`batch` exit code `1` reserved for genuine certificate-verification failures**: Inputs rejected by the `parse_standalone` language gate produce `UNKNOWN` rows without setting `"cert_error"`, so `batch` exits with `0`. Exit code `1` in `batch` now occurs solely when both expressions satisfy the certificate language and a certified stage emits a certificate that the standalone checker rejects.

Semantics of the two non-default switches and `REFUTED`:
- `--no-verify-cert` (`prove`) / `--no-verify-certs` (`batch`): Skips invoking `tools/verify_cert_standalone.py` on emitted certificates. Output records set `"certified": false` and `"cert_verified": null`; the result is **not** a certified verdict until checked by both standalone checkers.
- `--allow-uncertified` (`prove` and `batch`): Permits uncertified fallback stages (`N1`, `N1d`, `A4x`) to report `PROVED_EQUAL` on pairs that pass the `parse_standalone` input-language gate. Output records from uncertified stages set `"certified": false` and `"cert_verified": false`; these results carry no proof certificate.
- Pre-release adversarial testing found that `--no-verify-cert` and `--allow-uncertified` previously allowed `mba_equiv_cli.py` to report `PROVED_EQUAL` on non-equivalent pairs containing out-of-range left shifts (`>= 2^w`); the mandatory `parse_standalone` gate above closes both paths.
- `REFUTED` counterexamples: Every `REFUTED` verdict is confirmed on the original `(obf, out)` pair using the reference modular evaluator (`src/eval_ref.py:eval_dag_scalar`) modulo `2^w`. When an input lies outside the certificate format (for example, a shift amount `>= 2^w`), `REFUTED` can still be returned based on the reference evaluator's modular reading of that expression.

### 1.2 Worker Error and Termination Reasons

- `prover_internal_error:<ExceptionType>` (`"stage": "INTERNAL_ERROR"`): An unexpected Python `Exception` other than `MemoryError` occurred inside the worker while proving or checking a query; the CLI catches it, reports `UNKNOWN` with the exception class name, and continues processing subsequent queries (recycling the worker at the configured task/RSS thresholds).
- `child_oom_killed` (`"stage": "CHILD_OOM"`): Reserved strictly for the case where the Python worker explicitly caught `MemoryError` and sent an `OOM` control frame before exiting.
- `worker_died:*` (`"stage": "WORKER_DIED"`): Reported when the parent observes unexpected EOF on the worker stdout pipe and reaps the worker (`WORKER_REAP_WAIT_TIMEOUT_S = 5.0` s), distinguishing four cases: (1) `worker_died:signal_<N>` when the worker terminated within the wait timeout due to OS signal `N`; (2) `worker_died:exit_<code>` when the worker exited within the wait timeout with integer exit code `code`; (3) `worker_died:killed_by_parent_after_eof` when the worker closed its stdout pipe without exiting within the wait timeout and the parent sent `SIGKILL`; and (4) `worker_died:status_unavailable` when no worker process handle was attached (`proc is None`), `wait()` failed with a non-timeout error, or post-timeout signal delivery failed so no exit status could be obtained. Because the `4 GiB` `RLIMIT_AS` limit causes virtual-memory allocation calls to fail rather than delivering a dedicated kernel OOM signal, an allocation failure inside native C/C++/Rust extensions typically aborts the worker process indistinguishably from other native crashes; `worker_died:*` therefore reports only the observed exit status without guessing whether the cause was memory exhaustion.
- `parent_hard_killed` (`"stage": "HARD_KILL"`): The worker exceeded the per-query wall-clock deadline (`timeout_s + 0.15s`), so the parent terminated the worker's process group with `SIGKILL`.

---

## 2. Subcommand Reference

### 2.1 `prove`: Prove a Pair of Expressions

```bash
python3 scripts/mba_equiv_cli.py prove \
  --obf "(x ^ y) + 2 * (x & y)" \
  --out "x + y" \
  --width 64 \
  --timeout-s 10.0 \
  --cert-out example.cert.json
```

Optional flags:
- `--cert-out FILE`: Write the JSON (or `.json.gz`) certificate to `FILE` when `verdict == "PROVED_EQUAL"` and a certificate was emitted.
- `--inline-cert`: Embed `"certificate": {...}` directly in the stdout JSON object.
- `--allow-uncertified`: Also allow uncertified fallback stages (`N1`, `N1d`, `A4x`) to return `PROVED_EQUAL` marked with `"certified": false` and `"cert_verified": false` (off by default).
- `--no-verify-cert`: Skip online standalone certificate self-check; emits `"certified": false` and `"cert_verified": null` (off by default).

Example outputs:
- Certified equal (`exit 0`):
  ```json
  {"verdict":"PROVED_EQUAL","width":64,"stage":"A6","cert_type":"A6_CARRY_AUTOMATON_POTENTIAL","cert_sha256":"...","cert_verified":true,"certified":true,"ms":2.41,"cert_path":"example.cert.json"}
  ```
- Refuted with counterexample (`exit 10`):
  ```json
  {"verdict":"REFUTED","width":64,"stage":"A6","counterexample":{"x":1,"y":0},"ms":0.83}
  ```
- Unknown with reason (`exit 20`):
  ```json
  {"verdict":"UNKNOWN","width":64,"reason":"uncertified_stage:A4X","stage":"A4X","ms":4.12}
  ```

### 2.2 `verify-cert`: Verify a Certificate

Invokes ONLY `tools/verify_cert_standalone.py` (stdlib-only Python TCB; zero prover imports), or equivalently `node tools/verify_cert_standalone.mjs` (zero-npm single-file Node.js TCB):

```bash
python3 scripts/mba_equiv_cli.py verify-cert \
  --obf "(x ^ y) + 2 * (x & y)" \
  --out "x + y" \
  --width 64 \
  --cert example.cert.json
```

Direct standalone TCB invocations:
```bash
python3 tools/verify_cert_standalone.py --obf "(x ^ y) + 2 * (x & y)" --out "x + y" --width 64 --cert example.cert.json
node tools/verify_cert_standalone.mjs --obf "(x ^ y) + 2 * (x & y)" --out "x + y" --width 64 --cert example.cert.json
```

Output:
- Valid (`exit 0`): `{"ok":true,"error":null}`
- Rejected (`exit 1`): `{"ok":false,"error":"..."}`

### 2.3 `batch`: Process a JSONL File

Input JSONL schema (`.jsonl`, `.jsonl.gz`, or `-` for `stdin`):
```json
{"qid": "q1", "obf": "(x ^ y) + 2 * (x & y)", "out": "x + y", "width": 64}
{"qid": "q2", "obf": "x + 1", "out": "x + 2", "width": 64}
```

Command:
```bash
python3 scripts/mba_equiv_cli.py batch \
  --input queries.jsonl \
  --output results.jsonl \
  --workers 4 \
  --timeout-s 10.0 \
  --cert-jsonl-gz certs.jsonl.gz
```

Optional non-default switches (`--allow-uncertified`, `--no-verify-certs`) follow the exact same rules and `"certified": false` semantics as `prove`. Each worker runs in its own OS process group (`start_new_session=True`), fixed single-threaded BLAS/Rayon/OpenMP environment, `4 GiB` `RLIMIT_AS` hard memory cap, proactive worker recycling every `500` tasks or `1 GiB` `VmRSS`, and parent wall-clock `SIGKILL` at `timeout_s + 0.15s`.
