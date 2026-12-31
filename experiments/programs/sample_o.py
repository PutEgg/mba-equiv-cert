"""Reconstruct ordinary-driver study O from pinned rankings and the pinned Git tree metadata."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from .fetch import HERE, load
from .sample_l import check, entry
from .sample_m import EXCLUDE, table

from .sample_n import ADDITIONAL

SKIP=re.compile(
 r"crypt|hash|md5|sha\d|sha-\d|aes|blowfish|twofish|crc|poly1305|chacha|ssl|rsa|ecdsa|secp|keccak"
 r"|homomorph|cipher|sec[a-z]*ty|authentic|keygen|key-gen|malware|network|server|ctf|crack|vuln|fuzz|attack"
 r"|obfus|security|fingerprint|malic|cracker|cyber|syndrome|entropy-source|protected|evade|forensic|bypass|secret"
 r"|webshell|winsock|pwnd|steal|decrypt|encrypt|kill|ransom|ed255|trojan|hidden|password|secure|wallet|bitcoin"
 r"|aes|firewall|masterkey|png-steg|stegano|steg-|linux|u-boot|stm32|hal-driver|android|cortex|microblaze"
 r"|arduino|esp32|arduino|esp8266|zephyr|freebsd|siliconlabs|renesas|stm8|teensy|raspberry|xilinx|drivers|atmega"
 r"|demonstration|exercises?|tutorial|examples?|bootcamp|exercise|tutorial|project-euler|homework|leetcode|course"
 r"|education|learn-|practice|assignment|challenge|home-work|school|cheat|home_work|university|project[0-9]+"
 r"|opencv|sox-fork|ffmpeg|mplayer|fftw|luajit|vulkan|sha[23]|arm-none|benchmark|csapp|qemu|riscv-tests|bundle"
 r"|adventofcode|competitive|self-study|interview|datalab|data-lab|puzzle|knuth|quiz|turing|solutio|quiz|geeksforgeeks"
 r"|crackme|big[-_]?number|mpi[-_]?lib|gnutls|bitcoin|zstd[-_]?fork|compression-bench|secure|miracl"
 r"|^.*?/(?:lab|project|task|exam|demo)[-_0-9]|\b(?:mac|rdp|poc|worm|priv|aes|des|mitm|rat|cve|kernel|dcmtk)\b",re.I)

OTHER=re.compile(r"overflow|smash|sploit|steg|poison|malicious|bug-|bomb|exploit|swifft|falcon|k[gG]m|kgtemp|attack"
  r"|pirate|hack|anti-|protec|encodefile|decodefile|openrouter|bypass|remote|http|powershell|scanner|network|rogue"
  r"|payload|ak[0-9_]*battery|audiomark|credential|wiring|loader-|tty|kernel|pkasn|wasm|rdma|tcp|udp|shell|smb"
  r"|assembler|binary-analysis|tracer|recompiler|dasm|disassem|recomp|bootrom|free.?rtos|edu-|ECE\d+|alx-|tinyos|^(?:.+)/(?:hw|pt)[0-9]+"
  r"|trac[eiy]+r?|lora-|firmware|^.*?/[a-z]{2,4}-\d\d\d-|labs?|bootload|uefi|avx-test|injection|modchip|security"
  r"|^.+/(?:mips|arm)[-_.]isa|^.+/toolchains?|toolchain|obfus|protocol|fpga|unicorn|nios2|synthesi[s]?-test|freebsd"
  r"|mceliece|bn128|gost|octave|lattice|ntru|ring-lwe|testrunner|bluetooth|medical|genome|clinical|protein|genetic|patient"
  r"|win32|win64|windows|matlab|cuda|stm[0-9]|cortex|microcontroller|malis|wlan|uart|freertos|wifi|unpack|aircraft|radio|drone",re.I)
OMIT={2,6,10,16,17,32,33,39,40,42,50,52}
PINS={'projects-O.csv': '0bdb000d723fe20ca1c67debe016a625693bb827a190d6db2cc329df1c23d4a7', 'ranking-O.csv': 'a6b2c692ab0a36172dd48e5b0d66250f8ce69c725489951a1f0ab2b2055ee0b1', 'sources-O.json': '6d1a407945dff3e2f0c9cede284a9087b8007c5166c5119ed091878fa396a93e'}
INVENTORY="9c378721dd9836a5e2190a69be6b56e331ea39f0666405b62be2a52e23438f01"


def projects():
    owners={r["repo"].split("/")[0].casefold() for name in ["pilot",*"ABCDEFGHIJKLMN"]
            for r in load(HERE/("sources-"+name+".json"))}
    owners.update(r["repo"].split("/")[0].casefold() for name in ("topics-L","projects-M","projects-N")
                  for r in table(HERE/(name+".csv")))
    count=Counter()
    for r in table(HERE/"ranking-O.csv"):
        tag=int(r["stratum"])
        name=r["repo"]
        owner=name.split("/")[0].casefold()
        if tag in OMIT or OTHER.search(name) or EXCLUDE.search(name) or owner in owners or count[tag]>=24:
            continue
        if ADDITIONAL.search(name) or SKIP.search(name):
            continue
        owners.add(owner)
        count[tag]+=1
        yield r


def manifest(trees=None):
    for name,pin in PINS.items():
        check(sha256((HERE/name).read_bytes()).hexdigest()==pin,"changed input manifest")
    catalog=table(HERE/"projects-O.csv")
    items=load(HERE/"sources-O.json")
    check((len(catalog),len(items))==(531,464),"catalog")
    actual=[]
    for j,(t,r) in enumerate(zip(projects(),catalog,strict=True),1):
        key=f"o{j:03}"
        check(key==r["project"] and all(r[k]==v for k,v in t.items()),"rank")
        if trees is not None:
            direct=trees/(key+".json")
            if direct.is_file():
                store=json.loads(direct.read_bytes())
                check(not store["truncated"],"truncated tree")
                files=[u["path"] for u in store["tree"] if u["type"]=="blob" and u["mode"]!="120000"]
            else:
                file=trees/(sha256(r["repo"].encode()).hexdigest()+".json")
                data=json.loads(file.read_bytes())
                check(data["repo"]==r["repo"] and data["rev"]==r["revision"],"revision")
                files=list(data["paths"])
            sizes,cfg=entry(key,r["repo"],r["revision"],files)
            check(sizes==tuple(int(r[k]) for k in ("units","eligible","selected")),"file counts")
            if cfg:
                actual.append(cfg)
    if trees is not None:
        check(actual==items,"selected paths")
    check([(u["id"],u["repo"],u["rev"],len(u["files"])) for u in items]==
          [(r["project"],r["repo"],r["revision"],int(r["selected"])) for r in catalog
           if int(r["selected"])],"active projects")
    names=[r["id"]+"/"+p+"\n" for r in items for p in r["files"]]
    check(len(names)==7713 and sha256("".join(names).encode()).hexdigest()==INVENTORY,"units")
    return items


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("trees",nargs="?",type=Path)
    print(len(manifest(ap.parse_args().trees)),"selected projects with files")
