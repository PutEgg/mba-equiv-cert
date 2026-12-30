"""Wave C. Preserve selection and replace the whole-unit pipeline by default<O2>."""
from pathlib import Path
import sys

from . import extract, typed


# Minimal static configuration for the C frontend on x86-64 Linux.
HEADERS = {
    "bzip/bz_version.h": '#define BZ_VERSION "unconfigured"\n',
    "miniz/miniz_export.h": "#define MINIZ_EXPORT\n",
    "speex/speex_config_types.h": (
        "#include <stdint.h>\n"
        "typedef int16_t spx_int16_t;\n"
        "typedef uint16_t spx_uint16_t;\n"
        "typedef int32_t spx_int32_t;\n"
        "typedef uint32_t spx_uint32_t;\n"),
}


def configure(folder):
    for name, content in HEADERS.items():
        f = folder/"config"/name
        f.parent.mkdir(parents=True, exist_ok=True)
        if f.exists():
            if f.read_bytes() != content.encode("ascii"):
                raise ValueError("local configuration differs")
        else:
            f.write_bytes(content.encode("ascii"))


def main():
    if len(sys.argv) < 3:
        raise SystemExit("choose configure DIR, extract ... or typed ...")
    method = sys.argv.pop(1)
    if method == "configure":
        configure(Path(sys.argv[1]))
    elif method == "extract":
        extract.IN_PLACE = "default<O2>"
        extract.main()
    elif method == "typed":
        typed.IN_PLACE = "default<O2>"
        typed.main()
    else:
        raise SystemExit("unknown action")


if __name__ == "__main__":
    main()
