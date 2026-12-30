"""Wave D. Hold addresses of admitted functions in the original module."""
from pathlib import Path
import sys

from . import extract, typed
from .ir import complete, functions, project_source, Skip

HEADERS = {
    "ogg/config_types.h": """#pragma once
#include <stdint.h>
typedef int16_t ogg_int16_t;
typedef uint16_t ogg_uint16_t;
typedef int32_t ogg_int32_t;
typedef uint32_t ogg_uint32_t;
typedef int64_t ogg_int64_t;
typedef uint64_t ogg_uint64_t;
""",
    "speex/speexdsp_config_types.h": """#pragma once
#include <stdint.h>
typedef int16_t spx_int16_t;
typedef uint16_t spx_uint16_t;
typedef int32_t spx_int32_t;
typedef uint32_t spx_uint32_t;
""",
    "opj_config.h": """#pragma once
#define OPJ_HAVE_STDINT_H 1
#define OPJ_VERSION_MAJOR 2
#define OPJ_VERSION_MINOR 5
#define OPJ_VERSION_BUILD 0
""",
    "opj_config_private.h": """#pragma once
#define OPJ_HAVE_INTTYPES_H 1
#define OPJ_PACKAGE_VERSION "local"
#define OPJ_HAVE_FSEEKO 1
""",
    "libavutil/avconfig.h": """#pragma once
#define AV_HAVE_BIGENDIAN 0
#define AV_HAVE_FAST_UNALIGNED 1
""",
    "config.h": """#pragma once
#define ARCH_X86 0
#define HAVE_BIGENDIAN 0
#define HAVE_FAST_UNALIGNED 1
#define HAVE_INLINE_ASM 0
#define HAVE_AV_CONFIG_H 1
#define CONFIG_SMALL 0
#define HAVE_LIBC_MSVCRT 0
#define HAVE_MMX 0
#define HAVE_THREADS 0
#define CONFIG_HARDCODED_TABLES 0
""",
    "config_components.h": "#pragma once\n",
}


def configure(root):
    for key, contents in HEADERS.items():
        path = root/"config"/key
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists() and path.read_bytes() != contents.encode("ascii"):
            raise ValueError("inconsistent trial header")
        path.write_bytes(contents.encode("ascii"))


original_opt = extract.opt
marker = "retain-and-run-O2"


def optimize(ir, folder, pipeline):
    if pipeline == marker:
        eligible = []
        for name, f in functions(ir.decode()).items():
            if not project_source(name, f[0]):
                continue
            try:
                if complete(f).ops:
                    eligible.append(name)
            except Skip:
                pass
        if eligible:
            if b"@mba_trial_addresses" in ir:
                raise Skip("address_name_collision")
            addrs = ", ".join("ptr @"+x for x in sorted(eligible))
            definition = f"\n@mba_trial_addresses = constant [{len(eligible)} x ptr] [{addrs}]\n"
            ir += definition.encode("ascii")
        pipeline = "default<O2>"
    return original_opt(ir, folder, pipeline)


def main():
    if len(sys.argv) < 3:
        raise SystemExit("choose configure DIR, extract ... or typed ...")
    method = sys.argv.pop(1)
    if method == "configure":
        configure(Path(sys.argv[1]))
        return
    if method not in ("extract", "typed"):
        raise SystemExit("unknown action")
    target = extract if method == "extract" else typed
    target.IN_PLACE, target.opt = marker, optimize
    target.main()


if __name__ == "__main__":
    main()
