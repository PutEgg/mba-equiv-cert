# Acquisition log for wave A

The source manifest, solver code, eligibility rules, budgets and analysis
strata were committed in `417878f66f17ebe6d120b923f714b302e6393657` before
the first target archive download. The first fetch began at 12:50 UTC on
30 December 2026.

The libpng archive at `cd08bc1a156bbea2a981977936c7405d985a06f6` stores
the specified `pnglibconf.h.prebuilt` at the root instead of in `scripts/`.
The original fetch failed on that path. This acquisition-only correction
uses the sole existing copy at one of these two locations. It was made
before compiling any target project or observing any target outcome.
The source archive digest is
`00f64afd2f5da6a17ca3760252f795d9dd10be36e3ef96f17dd5549202b27557`.
No version, file glob, flag, sample, solver or endpoint changed.
