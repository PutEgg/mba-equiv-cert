# Command-Line Interface (`scripts/mba_equiv_cli.py`)

`scripts/mba_equiv_cli.py` provides three subcommands for non-SMT certified Mixed Boolean-Arithmetic (MBA) equivalence checking and independent certificate verification:

1. `prove` — prove or refute equivalence of one `(obf, out)` expression pair.
2. `verify-cert` — independently verify a proof certificate using the zero-dependency single-file TCB (`tools/verify_cert_standalone.py`).
3. `batch` — process a JSONL stream/file of expression pairs using process-group hard-kill (`start_new_session=True`, `SIGKILL`) and `4 GiB` virtual-memory (`RLIMIT_AS`) worker isolation.

---

## 1. Verdict Contract & Exit Codes

In default certified mode, every query that the CLI answers produces **exactly one of three verdicts** (a run that ends with exit code `2`, or with an uncaught error as described below the exit-code table, reports no verdict for the affected query):

| Verdict | Guarantee | Required Payload Field | `prove` Exit Code |
|---|---|---|---|
| `PROVED_EQUAL` | Both `obf` and `out` are accepted by `parse_standalone(expr, w)`, and `obf == out (mod 2^w)` for all `w`-bit inputs; in default mode, backed by a certificate checked by the standalone Python TCB (`"certified": true`). Under `--no-verify-cert(s)`, no certificate is verified in this run so `PROVED_EQUAL` always sets `"certified": false`; under `--allow-uncertified`, `PROVED_EQUAL` from an uncertified fallback stage carries no certificate and sets `"certified": false`, whereas `PROVED_EQUAL` from a certified stage is still verified as usual and sets `"certified": true` (unless `--no-verify-cert(s)` is also passed); each output record's own `"certified"` field is authoritative | `certified` (`true` iff a certified stage emitted a certificate that was verified by `tools/verify_cert_standalone.py` in this run), `cert_verified`, `cert_type`, `cert_sha256` (when a certificate was emitted, `prove` also adds `cert_path`, which is the `--cert-out` path or `null` without that option, and `certificate` with `--inline-cert`; `batch` adds `cert_path` to every output row, `null` unless a certificate for that row was written to `--cert-dir` or `--cert-jsonl-gz`) | `0` |
| `REFUTED` | `obf != out (mod 2^w)` at a concrete input assignment confirmed on the original pair by the reference modular evaluator | `counterexample` (`{var_name: int_value, ...}`) | `10` |
| `UNKNOWN` | Neither proved equal nor refuted within resource/fragment bounds | `reason` (non-empty string, e.g. `timeout`, `unproved`, `uncertified_stage:...`, `outside_certificate_language:...`, `cert_verification_failed:...`, `cert_missing:...`, `unconfirmed_cex_guard`, `prover_internal_error:...`, `child_oom_killed`, `parent_hard_killed`, `worker_died:signal_<N>`, `worker_died:exit_<code>`, `worker_died:killed_by_parent_after_eof`, `worker_died:status_unavailable`) | `20` |

### Summary of Exit Codes Across Subcommands

| Subcommand | Exit `0` | Exit `1` | Exit `2` | Exit `10` | Exit `20` |
|---|---|---|---|---|---|
| `prove` | `PROVED_EQUAL` | — | CLI argument error / failure to write the `--cert-out` file (no verdict is printed in either case) | `REFUTED` | `UNKNOWN` |
| `verify-cert` | Certificate valid (`ok: true`) | Certificate rejected (`ok: false`; a certificate file that does not exist is reported this way too) | CLI / argument error | — | — |
| `batch` | Batch completed with `0` certificate self-check failures | Certificate self-check failed on `>= 1` valid-language row (Section 1.1, item 3) | CLI argument error (including `--workers < 1`, `--width < 1` or `--timeout-s <= 0`) / an input row that is not valid JSON, is not an object with string `obf` and `out`, or has an invalid `width` / failure to open the input or output file; no row is processed in any of these cases | — | — |

This table lists the exit codes that the CLI sets itself. An error that the `prove` or `batch` parent process does not handle is not caught: Python prints a traceback and exits with its default status `1`, without reporting a verdict for the affected query (in `batch`, rows already written remain in the output and no further rows are written). Known cases: a worker start-up failure (Section 1.2); `--timeout-s nan`, which the argument check does not reject; and, in `batch`, an input file that is not valid UTF-8 text or (for `.gz` input) not a valid gzip stream, or an I/O error on a certificate output path (`--cert-dir`, `--cert-jsonl-gz`). In `batch` this status coincides with the exit code of Section 1.1, item 3; the traceback on standard error tells the two apart.

### 1.1 Mandatory Certificate-Language Gate and Non-Default Switches

Before `prove` or `batch` reports `PROVED_EQUAL` under **any** switch combination (including `--no-verify-cert` / `--no-verify-certs` and `--allow-uncertified`), both `obf` and `out` MUST be accepted by `parse_standalone(expr, w)` from `tools/verify_cert_standalone.py`. If the prover reports `PROVED_EQUAL` but either expression is rejected by `parse_standalone`, the CLI returns `UNKNOWN` instead (`exit 20` on `prove`; no effect on the `batch` exit code) with `"reason": "outside_certificate_language:<parser_error>"`, `"cert_verified": null`, and no `"cert_error"` field. The gate applies only to `PROVED_EQUAL`; `REFUTED` and other `UNKNOWN` results do not pass through it.

Consequences of this gate:
1. **Expressions outside the standalone parser grammar never return `PROVED_EQUAL`**: While `parse_standalone` lexes and parses `>>`, `//`, and `%` (so uncertified fallback stages can still process valid-syntax shifts/divisions when `--allow-uncertified` is passed), it rejects left shifts with shift count outside `[0, 2^w - 1]`, non-constant left shifts (`x << y`), bit-widths above `4096`, integer literals exceeding `4096` digits, and any whitespace other than ASCII space, tab, `\n`, or `\r` (as well as a leading UTF-8 BOM). Non-constant left shifts (`x << y`) are routed by the dispatcher to the symbolic fallback stage (which itself requires constant shift counts and returns `UNKNOWN` with `"reason": "shl_nonconst"`), and the `parse_standalone` gate ensures the CLI never reports `PROVED_EQUAL` on them under any flag setting.
2. **Execution order and reason string for out-of-range constant shifts**: The prover runs first (`prove_joint_pair(..., emit_cert=True)`) and may construct a certificate object in memory; when the prover returns `PROVED_EQUAL`, the `parse_standalone` gate runs before writing or checking that certificate. When the gate fails (for example on `x << (15 + 1)` vs `0` at `w = 4`), the certificate is not written out (`--cert-out` writes no file and `--inline-cert` embeds no object), the standalone checker is not called, and the CLI returns `UNKNOWN` with `"reason": "outside_certificate_language:..."` (`"cert_verified": null`) rather than `"cert_verification_failed:..."`.
3. **`batch` exit code `1` reserved for certificate self-check failures**: Inputs rejected by the `parse_standalone` language gate produce `UNKNOWN` rows without setting `"cert_error"`, so they never cause exit code `1`. A `batch` run that completes exits with `1` only when, on at least one row whose two expressions both satisfy the certificate language, a certified stage reported `PROVED_EQUAL` and either the standalone checker rejected the emitted certificate (`"reason": "cert_verification_failed:..."`) or, as an internal-consistency guard, the stage returned no certificate object (`"reason": "cert_missing:<stage>"`). Such rows are reported as `UNKNOWN` with `"cert_verified": false` and a `"cert_error"` field.

Semantics of the two non-default switches and `REFUTED`:
- `--no-verify-cert` (`prove`) / `--no-verify-certs` (`batch`): Skips invoking `tools/verify_cert_standalone.py` on emitted certificates. A `PROVED_EQUAL` record from a certified stage then sets `"certified": false` and `"cert_verified": null`; its certificate is still emitted, unverified (`cert_sha256` is set, and `--cert-out` / `--inline-cert` / `--cert-dir` / `--cert-jsonl-gz` still write it), and the result is **not** a certified verdict until that certificate is checked by both standalone checkers. Records from uncertified stages are not affected by this switch (see the next item).
- `--allow-uncertified` (`prove` and `batch`): Permits uncertified fallback stages (`N1`, `N1d`, `A4x`; printed in the `"stage"` field as `N1`, `N1D_<substage>` and `A4X`) to report `PROVED_EQUAL` on pairs that pass the `parse_standalone` input-language gate. `PROVED_EQUAL` records from uncertified stages set `"certified": false` and `"cert_verified": false` (also when `--no-verify-cert(s)` is passed at the same time) and carry no proof certificate. Results from certified stages are not affected by this switch: they are still verified as in default mode (`"certified": true` and `"cert_verified": true` on acceptance), unless `--no-verify-cert(s)` is also passed.
- Pre-release adversarial testing found that `--no-verify-cert` and `--allow-uncertified` previously allowed `mba_equiv_cli.py` to report `PROVED_EQUAL` on non-equivalent pairs containing out-of-range left shifts (`>= 2^w`); the mandatory `parse_standalone` gate above closes both paths.
- `REFUTED` counterexamples: Every `REFUTED` verdict is confirmed on the original `(obf, out)` pair using the reference modular evaluator (`src/eval_ref.py:eval_dag_scalar`) modulo `2^w`. When an input lies outside the certificate format (for example, a shift amount `>= 2^w`), `REFUTED` can still be returned based on the reference evaluator's modular reading of that expression.

### 1.2 Worker Error and Termination Reasons

- `prover_internal_error:<ExceptionType>` (`"stage": "INTERNAL_ERROR"`): An unexpected Python `Exception` other than `MemoryError` occurred inside the worker while proving or checking a query; the CLI catches it, reports `UNKNOWN` with the exception class name, and continues processing subsequent queries (recycling the worker at the configured task/RSS thresholds).
- `child_oom_killed` (`"stage": "CHILD_OOM"`): Reserved strictly for the case where the Python worker explicitly caught `MemoryError` and sent an `OOM` control frame before exiting.
- `worker_died:*` (`"stage": "WORKER_DIED"`): Reported when the parent observes unexpected EOF on the worker stdout pipe and reaps the worker (`WORKER_REAP_WAIT_TIMEOUT_S = 5.0` s), distinguishing four cases: (1) `worker_died:signal_<N>` when the worker terminated within the wait timeout due to OS signal `N`; (2) `worker_died:exit_<code>` when the worker exited within the wait timeout with integer exit code `code`; (3) `worker_died:killed_by_parent_after_eof` when the worker closed its stdout pipe without exiting within the wait timeout and the parent sent `SIGKILL`; and (4) `worker_died:status_unavailable` when no worker process handle was attached (`proc is None`), `wait()` failed with a non-timeout error, or post-timeout signal delivery failed so no exit status could be obtained. Because the `4 GiB` `RLIMIT_AS` limit causes virtual-memory allocation calls to fail rather than delivering a dedicated kernel OOM signal, an allocation failure inside native C/C++/Rust extensions typically aborts the worker process indistinguishably from other native crashes; `worker_died:*` therefore reports only the observed exit status without guessing whether the cause was memory exhaustion.
- `parent_hard_killed` (`"stage": "HARD_KILL"`): The worker did not answer within the per-query wall-clock deadline (`timeout_s + 0.15s`), or, for a `PROVED_EQUAL` from a certified stage, it announced the certificate phase in time but did not deliver the final record within a further `30 s` safety cap (`CERT_VERIFY_SAFETY_CAP_S`); in either case the parent terminated the worker's process group with `SIGKILL`. The certificate phase covers serialising and writing the certificate and, unless `--no-verify-cert(s)` is passed, the standalone self-check, so the cap also applies under `--no-verify-cert(s)`.
- Worker start-up failure (no verdict record): if a worker process fails its readiness handshake, the CLI raises an uncaught exception; Python prints a traceback and exits with status `1`, and no verdict is reported for the affected query (in `batch`, rows already written remain in the output). The exception type depends on the failure: for example `RuntimeError` when the worker's output ends before a handshake line (it exits or is killed first), when no line arrives within `30 s` of the worker being started, or when the line is a JSON object whose `ready` field is not true; and `json.JSONDecodeError` when the first output line is text that is not JSON. This case is not reported as `worker_died:*`.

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
- `--inline-cert`: Embed `"certificate": {...}` directly in the stdout JSON object, under the same condition as `--cert-out` (`verdict == "PROVED_EQUAL"` and a certificate was emitted).
- `--allow-uncertified`: Also allow uncertified fallback stages (`N1`, `N1d`, `A4x`; printed `"stage"` values `N1`, `N1D_<substage>`, `A4X`) to return `PROVED_EQUAL` marked with `"certified": false` and `"cert_verified": false` (off by default).
- `--no-verify-cert`: Skip online standalone certificate self-check (off by default); a `PROVED_EQUAL` from a certified stage then emits `"certified": false` and `"cert_verified": null`, and its certificate is still produced, unverified: `cert_sha256` is set, and `--cert-out` / `--inline-cert`, when passed, still write or embed it.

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

Optional non-default switches (`--allow-uncertified`, `--no-verify-certs`) follow exactly the same rules as in `prove` (Section 1.1); each `PROVED_EQUAL` row's own `"certified"` field is authoritative. Each worker runs in its own OS process group (`start_new_session=True`), fixed single-threaded BLAS/Rayon/OpenMP environment, `4 GiB` `RLIMIT_AS` hard memory cap, proactive worker recycling every `500` tasks or `1 GiB` `VmRSS`, and parent wall-clock `SIGKILL` at `timeout_s + 0.15s` (plus the `30 s` certificate-phase cap described in Section 1.2).
