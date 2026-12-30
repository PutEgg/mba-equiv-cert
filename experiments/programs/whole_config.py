"""Frozen, local configuration substitutes for E. Do not run project builds."""
from pathlib import Path
from argparse import ArgumentParser

HEADERS = {
    "vpx/vpx_config.h": """#define INLINE inline
#define RESTRICT restrict
#define VPX_ARCH_X86_64 1
#define HAVE_GCC 1
#define HAVE_GCC_VECTOR_MATH 0
#define HAVE_PTHREAD_H 1
#define CONFIG_VP8 1
#define CONFIG_VP9 1
#define CONFIG_VP9_HIGHBITDEPTH 0
#define CONFIG_VP9_ENCODER 1
#define CONFIG_VP9_DECODER 1
#define CONFIG_ENCODERS 1
#define CONFIG_DECODERS 1
#define CONFIG_PIC 1
#define CONFIG_RUNTIME_CPU_DETECT 0
""",
    "aom/aom_config.h": """#define INLINE inline
#define RESTRICT restrict
#define ARCH_X86_64 1
#define HAVE_GCC 1
#define HAVE_PTHREAD_H 1
#define CONFIG_AV1 1
#define CONFIG_AV1_ENCODER 1
#define CONFIG_AV1_DECODER 1
#define CONFIG_HIGHBITDEPTH 0
#define CONFIG_AOM_HIGHBITDEPTH 0
#define CONFIG_RUNTIME_CPU_DETECT 0
""",
    "dav1d/config.h": """#define ARCH_X86 1
#define ARCH_X86_64 1
#define HAVE_ASM 0
#define HAVE_POSIX_MEMALIGN 1
#define HAVE_UNISTD_H 1
#define HAVE_DLSYM 1
#define HAVE_CLOCK_GETTIME 1
#define HAVE_GETAUXVAL 1
#define CONFIG_8BPC 1
#define CONFIG_16BPC 0
#define ENDIANNESS_BIG 0
""",
    "dav1d/vcs_version.h": '#define DAV1D_VERSION "study"\n',
    "dav1d/dav1d/version.h": """#define DAV1D_API_VERSION_MAJOR 7
#define DAV1D_API_VERSION_MINOR 0
#define DAV1D_API_VERSION_PATCH 0
""",
    "jpeg/jconfig.h": """#define JPEG_LIB_VERSION 62
#define LIBJPEG_TURBO_VERSION 3.0.0
#define LIBJPEG_TURBO_VERSION_NUMBER 3000000
#define C_ARITH_CODING_SUPPORTED 1
#define D_ARITH_CODING_SUPPORTED 1
#define MEM_SRCDST_SUPPORTED 1
#define BITS_IN_JSAMPLE 8
""",
    "jpeg/jconfigint.h": """#define BUILD "study"
#define INLINE inline
#define THREAD_LOCAL __thread
#define PACKAGE_NAME "study"
#define VERSION "study"
#define SIZEOF_SIZE_T 8
#define HAVE_BUILTIN_CTZL 1
#define FALLTHROUGH
#define HIDDEN __attribute__((visibility("hidden")))
""",
    "audio/config.h": """#define HAVE_INTTYPES_H 1
#define HAVE_STDINT_H 1
#define HAVE_UNISTD_H 1
#define CPU_IS_LITTLE_ENDIAN 1
#define CPU_IS_BIG_ENDIAN 0
#define SIZEOF_INT 4
#define SIZEOF_LONG 8
#define SIZEOF_LONG_LONG 8
#define SIZEOF_SF_COUNT_T 8
""",
    "mgba/mgba/flags.h": "#define M_CORE_GB 1\n#define M_CORE_GBA 1\n",
    "mgba/mgba/core/flags.h": "#define M_CORE_GB 1\n#define M_CORE_GBA 1\n",
    "haru/hpdf_config.h": """#define HAVE_STDINT_H 1
#define HAVE_STDLIB_H 1
#define HAVE_STRING_H 1
#define HAVE_STRINGS_H 1
#define HAVE_MATH_H 1
#define HAVE_FCNTL_H 1
#define HAVE_UNISTD_H 1
#define HAVE_STDDEF_H 1
#define HAVE_SYS_TYPES_H 1
#define HAVE_SYS_STAT_H 1
#define HAVE_INTTYPES_H 1
""",
}
for name in ("vpx_dsp", "vpx_scale", "vp8", "vp9"):
    HEADERS["vpx/"+name+"_rtcd.h"] = ""
for name in ("aom_dsp", "aom_scale", "av1"):
    HEADERS["aom/"+name+"_rtcd.h"] = ""


def configure(root):
    for name, data in HEADERS.items():
        path = root/"compat"/name
        content = ("#pragma once\n"+data).encode("ascii")
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists():
            path.write_bytes(content)
        if path.read_bytes() != content:
            raise ValueError("configuration differs from protocol")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    configure(parser.parse_args().root)
