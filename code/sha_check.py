"""SHA-256 reader's check for the weight 17 class list (the weight 17 proof).

Usage (from this directory):
  python3 -I vsr_exact.py 17 w17.json          # the missing-types paper's exact search, about 5 s
  python3 -I sha_check.py w17.json             # compare with the missing-types paper's list
  python3 -I sha_check.py                      # Lean literal only
  python3 -I sha_check.py --out PATH [w17.json]  # write the class list to PATH instead of
                                               # classes17.txt beside this script (for a
                                               # read-only directory); PATH '-' writes none

Parses ../lean/VanishingSums/Data/C17.lean, decodes each packed class with the
MSB-first unpack of Search.lean (c = pack l.reverse, base 2^19, length prefix, so the
digits from the top give l), renders classes17.txt (one class per line, 17 exponents
separated by spaces, LF), checks its SHA-256 against EXPECTED, and compares with the
list rendered from the missing-types paper's vsr_exact output. Exits nonzero on any mismatch.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
C17 = os.path.join(HERE, '..', 'lean', 'VanishingSums', 'Data', 'C17.lean')
OUT = os.path.join(HERE, 'classes17.txt')
EXPECTED = '20bfffc66e5b87e2248ebe9424b7e248a1f6ea40ecdb13684f0b3af6c426e689'
W, B, COUNT = 17, 1 << 19, 8260

def unpack_lean(c):
    # Lean: unpack w c = (range w).map (c / 2^(19 i) % 2^19), least significant first,
    # and the convention is unpack 17 c = l.
    return [(c // B ** i) % B for i in range(W)]

def render(classes):
    return ''.join(' '.join(map(str, l)) + '\n' for l in classes)

def sha(s):
    return hashlib.sha256(s.encode('ascii')).hexdigest()

def main():
    args = sys.argv[1:]
    out = OUT
    if '--out' in args:
        i = args.index('--out')
        if i + 1 >= len(args):
            raise SystemExit('--out needs a path')
        out = args[i + 1]
        del args[i:i + 2]
    src = open(C17, encoding='utf-8').read()
    m = re.search(r'def C17 : List Nat := \[([0-9,\s]*)\]', src)
    if not m:
        raise SystemExit('C17 literal not found')
    packed = [int(x) for x in m.group(1).replace('\n', '').split(',')]
    classes = [unpack_lean(c) for c in packed]
    ok = True
    for l in classes:
        if len(l) != W or l != sorted(l) or l[0] != 0 or not all(0 <= x < 510510 for x in l):
            ok = False
    if not ok or len(classes) != COUNT:
        print('FAIL: shape check'); sys.exit(1)
    text = render(classes)
    h = sha(text)
    if out != '-':
        with open(out, 'w', encoding='ascii', newline='\n') as f:
            f.write(text)
    print('count', len(classes))
    print('sha256 classes17.txt', h)
    rc = 0
    if h != EXPECTED:
        print('MISMATCH with recorded SHA-256', EXPECTED); rc = 1
    if args:
        d = json.load(open(args[0]))
        other_list = [sorted(x) for x in d['classes'][str(W)]]
        other_text = render(other_list)
        print('missing-types list count', len(other_list), 'sha256 rendered', sha(other_text))
        same_order = other_text == text
        same_set = sorted(other_text.splitlines()) == sorted(text.splitlines())
        print('same order, byte equal:', same_order)
        print('same set of lines:', same_set)
        if not same_set:
            rc = 1
    else:
        print('missing-types list: not given (pass the vsr_exact json)')
    sys.exit(rc)

main()
