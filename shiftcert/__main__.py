import argparse
import json
from pathlib import Path
import sys
from .prove import prove


def main():
    ap = argparse.ArgumentParser(description="Check two wrapping word expressions. >> is zero-fill.")
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, help="Write a proved certificate to a new file")
    ap.add_argument("--only", choices=("cover", "diagram", "plain"))
    opts = ap.parse_args()
    try:
        result = prove(opts.left, opts.right, opts.width, only=opts.only)
        if opts.cert and result["status"] == "PROVED":
            proof = result.pop("certificate")
            with opts.cert.open("x", encoding="ascii") as fp:
                fp.write(json.dumps(proof, separators=(",", ":"))+"\n")
            result["certificate_file"] = str(opts.cert)
        print(json.dumps(result, separators=(",", ":")))
    except (ValueError, OSError, RecursionError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
