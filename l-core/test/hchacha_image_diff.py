#!/usr/bin/env python3
"""RC-03 step 4: crypto_core_hchacha20's image under QEMU, against the model, libsodium's vectors, and clang's build of the pinned file.

`HChaChaBytes.hchacha_ct_bytes` says the 6636-byte image is constant time on the model with its output, and `hchacha_bound_bytes` that it
runs at most 11595 instructions. Here:

  model     QEMU runs the image on every input; its stdout and exit status equal the model's
  vectors   the ten HChaCha20 vectors of the release's test/default/xchacha20.c come out of the image under QEMU
  clang     the image's output equals clang's build of the pinned core_hchacha20.c, natively, at -O0 and -O2
  trace     on the first TRACED inputs QEMU is logged instruction by instruction: PCs, load and store addresses, the bytes `write` reads,
            and the count all equal the model's, so they are the same for every key
  secret    on the model, the leakage and cost are the same on every input
  budget    every run is within 11595 instructions

Vacuity, so that agreement means something:
  - clang's build with one rotation changed (7 to 6) differs from the image on every input;
  - the leaky image, which also loads k[x4 & 31] and throws it away, gives the same output as the image on every input, so no test of outputs
    sees it, and its trace under QEMU differs between two keys, in one address and nothing else.

Only TRACED runs are logged: a log is about 10000 register dumps. The rest are compared by stdout and status. `out` starts as random bytes,
which are public here. clang runs natively: this says nothing about clang's riscv64 code, QEMU's fidelity to hardware, or time.

Usage, from l-core/ after `lake build`: python3 test/hchacha_image_diff.py <scratch directory>
"""
import hashlib
import os
import random
import re
import shutil
import struct
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from image2_diff import access, elf  # noqa: E402

D = '../third_party/libsodium-1.0.20/'
PINS = {
    'core_hchacha20.c': '9c891c646f9e6ec20d0597464d5d987512697a3d5b00051ad9ed67501ebdecc9',
    'common.h': '3fdf08c849845319595e6e3964c9567d9b315ab4d293054b5b84b0415a0f2e56',
    'crypto_core_hchacha20.h': 'd2a265946fab3fddb8ee4b7ee6b3fb34b6526efa6ba45c6609c7e395ed302fc1',
    'xchacha20.c': 'a35a93ad9c3691a5be6eb5a1a74b229ab5d8d40c804bae27c01738d295f5a96f',
}
ROT_OLD, ROT_NEW = 'C += D; B = ROTL32(B ^ C,  7);', 'C += D; B = ROTL32(B ^ C,  6);'
BUDGET = 11595
TRACED = 20
CODE_BASE = 0x100b0

MAIN = r"""
#include <stdio.h>
#include <string.h>
#include "crypto_core_hchacha20.h"
static void unhex(const char *s, unsigned char *o, size_t n) {
    size_t i; unsigned v;
    for (i = 0; i < n; i++) { sscanf(s + 2 * i, "%2x", &v); o[i] = (unsigned char) v; }
}
int main(void) {
    char ks[80], is[80];
    while (scanf("%79s %79s", ks, is) == 2) {
        unsigned char out[32], in[16], k[32];
        size_t i;
        if (strlen(ks) != 64 || strlen(is) != 32) return 2;
        unhex(ks, k, 32); unhex(is, in, 16);
        if (crypto_core_hchacha20(out, in, k, NULL) != 0) return 3;
        for (i = 0; i < 32; i++) printf("%02x", out[i]);
        printf("\n");
    }
    return 0;
}
"""


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, **kw)
    if r.returncode != 0:
        sys.exit(f"failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")
    return r.stdout


def clang(d, name, text, opt, cases):
    s = f'{d}/{name}'
    shutil.rmtree(s, ignore_errors=True)
    os.makedirs(f'{s}/private')
    open(f'{s}/core_hchacha20.c', 'w').write(text)
    shutil.copy(D + 'crypto_core_hchacha20.h', s)
    shutil.copy(D + 'common.h', f'{s}/private/common.h')
    open(f'{s}/export.h', 'w').write('#define SODIUM_EXPORT\n')
    open(f'{s}/main.c', 'w').write(MAIN)
    sh(['clang', '-Wall', '-Werror', '-DCONFIGURED=1', opt, '-I', s, f'{s}/main.c', f'{s}/core_hchacha20.c', '-o', f'{s}/exe'])
    out = sh([f'{s}/exe'], input=''.join(f'{k.hex()} {i.hex()}\n' for _, i, k in cases)).split()
    assert len(out) == len(cases)
    return [bytes.fromhex(x) for x in out]


def write_elf(d, name, code, case):
    p = f'{d}/{name}'
    with open(p, 'wb') as f:
        f.write(elf(code, b''.join(case)))
    os.chmod(p, 0o700)
    return p


def traced(p, code):
    """QEMU's run as the model's leakage: each instruction's PC, then the address a load or store touches, or those `write` reads."""
    log = p + '.log'
    subprocess.run(['qemu-riscv64', '-one-insn-per-tb', '-d', 'cpu,nochain', '-D', log, p], stdout=subprocess.DEVNULL,
                   stderr=subprocess.DEVNULL, timeout=300)
    steps, regs, pc = [], {}, None
    for line in open(log, errors='replace'):
        m = re.match(r'\s*pc\s+([0-9a-f]+)', line)
        if m:
            if pc is not None:
                steps.append((pc, regs))
            pc, regs = int(m.group(1), 16), {}
            continue
        for n, v in re.findall(r'x(\d+)/\w+\s+([0-9a-f]+)', line):
            regs[int(n)] = int(v, 16)
    steps.append((pc, regs))
    os.remove(log)
    out = []
    for pc, regs in steps:
        out.append(f'P {pc}')
        word = struct.unpack('<I', code[pc - CODE_BASE:pc - CODE_BASE + 4])[0]
        a = access(word, regs)
        if a is not None:
            out.append(f'A {a}')
        if word == 0x73 and regs[17] == 64:
            out += [f'A {regs[11] + j}' for j in range(regs[12])]
    return out, len(steps)


def main():
    d = os.path.abspath(sys.argv[1])
    os.makedirs(d, exist_ok=True)
    for f, h in PINS.items():
        if hashlib.sha256(open(D + f, 'rb').read()).hexdigest() != h:
            sys.exit(f + ' does not match its pinned sha256')
    vec = [re.search(r'\{ "([0-9a-f]{64})", "([0-9a-f]{32})", "([0-9a-f]{64})" \}', l).groups()
           for l in open(D + 'xchacha20.c').read().split('\n')[20:30]]
    vec = [tuple(bytes.fromhex(x) for x in v) for v in vec]
    r = random.Random(20261217)
    rb = lambda n: bytes(r.randrange(256) for _ in range(n))
    # (out on entry, in, k), as the data segment holds them. `out` is public, so it is fixed while the secrets move.
    o0 = rb(32)
    cases = [(o0, i, k) for k, i, _ in vec] + [(o0, bytes([x]) * 16, bytes([x]) * 32) for x in (0, 255)]
    cases += [(o0, rb(16), rb(32)) for _ in range(200)]
    # Two keys that differ in their first byte only, for the leaky image.
    two = [(o0, bytes(16), bytes([b]) + bytes(31)) for b in (0, 8)]

    sh(['lake', 'build', 'LCore:static'])
    prefix = sh(['lean', '--print-prefix']).strip()
    sh(['lake', 'env', 'lean', '-c', f'{d}/ipred.c', 'test/HChaChaImagePred.lean'])
    sh([f'{prefix}/bin/leanc', '-O2', '-c', '-o', f'{d}/ipred.o', f'{d}/ipred.c'])
    sh([f'{prefix}/bin/leanc', '-o', f'{d}/ipred', f'{d}/ipred.o', '.lake/build/lib/libLCore_LCore.a'])
    runs = [('hch', c) for c in cases] + [('leaky', c) for c in two + cases]
    sh([f'{d}/ipred', d], input=''.join(f"{n} {' '.join(map(str, struct.unpack('<10Q', b''.join(c))))}\n" for n, c in runs))
    pred = []
    for (n, _), l in zip(runs, open(f'{d}/pred.txt').read().splitlines(), strict=True):
        name, so, rt, tail = [x.strip() for x in l.split('|')]
        assert name == n
        o, c, same = tail.split()
        pred.append((bytes(int(v) for v in so.split()), rt, o, int(c), same == 'true'))
    hp, lp2, lp = pred[:len(cases)], pred[len(cases):len(cases) + 2], pred[len(cases) + 2:]
    code = {n: open(f'{d}/{n}.bin', 'rb').read() for n in ('hch', 'leaky')}

    fails = 0

    def line(ok, text):
        nonlocal fails
        fails += not ok
        print(f"{'ok  ' if ok else 'FAIL'} {text}", flush=True)

    def qemu(name, c, j):
        p = write_elf(d, f'{name}{j}', code[name], c)
        q = subprocess.run(['qemu-riscv64', p], capture_output=True, timeout=60)
        os.remove(p)
        return q.stdout, q.returncode

    line(len(code['hch']) == 6636 and all(o == 'done' and rt == '0' and len(so) == 32 for so, rt, o, _, _ in pred),
         f'the model: {len(pred)} runs of two images end done, with 32 bytes out and 0 returned')
    q = [qemu('hch', c, j) for j, c in enumerate(cases)]
    bad = sum(x != (m[0], 0) for x, m in zip(q, hp))
    line(bad == 0, f'model: stdout and status under QEMU equal the model\'s on {len(cases)} inputs ({bad} differ)')
    line([x[0] for x in q[:10]] == [v[2] for v in vec], 'vectors: the image under QEMU gives libsodium\'s ten HChaCha20 vectors')
    orig = open(D + 'core_hchacha20.c').read()
    assert orig.count(ROT_OLD) == 1
    for opt in ('-O0', '-O2'):
        c = clang(d, 'src' + opt, orig, opt, cases)
        bad = sum(x[0] != y for x, y in zip(q, c))
        line(bad == 0, f'clang {opt} on the pinned file equals the image under QEMU on {len(cases)} inputs ({bad} differ)')
    costs = {m[3] for m in hp}
    line(all(m[4] for m in hp) and len(costs) == 1, f'secret: on the model one trace and one cost, {sorted(costs)}, for {len(cases)} inputs')
    line(max(costs) <= BUDGET, f'budget: within {BUDGET}')
    want = open(f'{d}/trace_hch.txt').read().splitlines()
    bad = 0
    for j, c in enumerate(cases[:TRACED]):
        p = write_elf(d, f't{j}', code['hch'], c)
        t, n = traced(p, code['hch'])
        bad += not (t == want and n == hp[j][3])
        os.remove(p)
    line(bad == 0, f'trace: {TRACED} logged runs, PCs, addresses and count equal the model\'s, {len(want)} observations each ({bad} differ)')

    mut = clang(d, 'mut', orig.replace(ROT_OLD, ROT_NEW), '-O2', cases)
    eq = sum(x[0] == y for x, y in zip(q, mut))
    line(eq == 0, f'vacuity: with one rotation changed, clang differs from the image on every input ({eq} equal)')
    lq = [qemu('leaky', c, j) for j, c in enumerate(cases)]
    bad = sum(x != y or x != (m[0], 0) for x, y, m in zip(q, lq, lp))
    line(bad == 0, f'vacuity: the leaky image\'s output is the image\'s on all {len(cases)} inputs, under QEMU and on the model ({bad} differ)')
    lt = []
    for j, c in enumerate(two):
        p = write_elf(d, f'l{j}', code['leaky'], c)
        lt.append(traced(p, code['leaky'])[0])
        os.remove(p)
    diff = [(x, y) for x, y in zip(*lt) if x != y]
    line(len(lt[0]) == len(lt[1]) and diff == [('A 131120', 'A 131128')] and not lp2[1][4] and
         lt[0] == open(f'{d}/trace_leaky.txt').read().splitlines(),
         f'vacuity: the leaky image\'s trace under QEMU differs between two keys, in {len(diff)} of {len(lt[0])} observations: {diff[:3]}')
    print(f'hchacha-image-diff: {fails} failed')
    return 1 if fails else 0


sys.exit(main())
