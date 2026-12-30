"""Synthetic, fixed build parameters used only to emit scalar IR."""
from argparse import ArgumentParser
from pathlib import Path

HEADERS = {
    "tcc/config.h": '#define TCC_VERSION "0.9.28"\n#define CONFIG_TCCDIR "."\n',
    "zbar/config.h": """#define HAVE_STDINT_H 1
#define HAVE_INTTYPES_H 1
#define HAVE_SYS_TIME_H 1
#define HAVE_UNISTD_H 1
#define ENABLE_EAN 1
#define ENABLE_I25 1
#define ENABLE_CODE39 1
#define ENABLE_CODE128 1
#define ENABLE_QRCODE 1
#define ENABLE_DATABAR 1
#define ENABLE_CODABAR 1
#define ENABLE_CODE93 1
""",
    "expat/expat/lib/expat_config.h": """#define BYTEORDER 1234
#define HAVE_MEMMOVE 1
#define HAVE_STDINT_H 1
#define HAVE_UNISTD_H 1
#define XML_CONTEXT_BYTES 1024
#define XML_NS 1
#define XML_GE 1
#define XML_DTD 1
#define XML_DEV_URANDOM 1
""",
    "samplerate/config.h": """#define HAVE_STDINT_H 1
#define HAVE_STDBOOL_H 1
#define HAVE_UNISTD_H 1
#define HAVE_LRINT 1
#define HAVE_LRINTF 1
#define CPU_CLIPS_NEGATIVE 0
#define CPU_CLIPS_POSITIVE 0
#define PACKAGE "libsamplerate"
#define VERSION "study"
""",
    "x264/config.h": """#define ARCH_X86_64 1
#define SYS_LINUX 1
#define HAVE_THREAD 0
#define HAVE_MALLOC_H 1
#define HAVE_POSIX_MEMALIGN 1
#define HAVE_STRING_H 1
#define SIZEOF_VOID_P 8
#define WORDS_BIGENDIAN 0
#define HAVE_BITDEPTH8 1
#define HAVE_BITDEPTH10 0
#define HAVE_MMX 0
#define HAVE_OPENCL 0
#define HAVE_LOG2F 1
#define HAVE_STRTOK_R 1
#define HAVE_CLOCK_GETTIME 1
#define HAVE_VECTOREXT 0
""",
    "x264/x264_config.h": """#define X264_GPL 1
#define X264_INTERLACED 1
#define X264_BIT_DEPTH 8
#define X264_CHROMA_FORMAT 0
#define X264_VERSION "study"
#define X264_POINTVER "study"
""",
    "wamr/core/version.h": """#define WAMR_VERSION_MAJOR 2
#define WAMR_VERSION_MINOR 0
#define WAMR_VERSION_PATCH 0
""",
    "plist/config.h": """#define HAVE_STDINT_H 1
#define HAVE_STDLIB_H 1
#define HAVE_STRNDUP 1
#define HAVE_STRPTIME 1
#define HAVE_TIMEGM 1
#define PACKAGE_VERSION "study"
""",
    "vid/src/libvidstab_version.h": '#define LIBVIDSTAB_VERSION "study"\n',
}


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    for_root = ap.parse_args().directory
    for path, data in HEADERS.items():
        f = for_root/path
        if f.exists():
            continue
        with f.open("x", encoding="ascii", newline="") as file:
            file.write(data)
