#!/usr/bin/env python3
"""Strip comments from Lean 4 source, to show that two files differ only in comments.

Lexing rules (Lean 4 surface syntax):
  * `--` starts a line comment that runs to the end of the line.
  * `/-` starts a block comment, which nests: every `/-` inside it opens a level and every `-/` closes one.
    This covers `/-- ... -/` (doc comments) and `/-! ... -/` (module docs). Inside a block comment, strings and
    `--` are not special (Lean does not lex them there).
  * String literals "..." with backslash escapes, and raw strings r"..." / r#"..."# : `--` and `/-` inside a
    string are text, not comments. A string is kept verbatim.
  * Char literals ('a', '-', '\\n', '\\'', '\\x41', '\\u{3b1}'): kept verbatim. A `'` right after an identifier
    character (as in `h'` or `normal_form'`) is part of the identifier, not a char literal.
Output: the code tokens only. Normalisation choice: every maximal run of whitespace in code, and every removed
comment, becomes a single space; string and char literals are not touched; leading and trailing space is dropped.
So two files give the same output exactly when their code, strings and char literals are the same and they differ
only in comments and in whitespace.

Usage:
  strip_comments.py selftest                       check the fixture (also run before every other mode)
  strip_comments.py strip FILE                     print the stripped text
  strip_comments.py check LIST NEWROOT OLDROOT RECROOT OUT_CHECK OUT_TABLE
      LIST: one path per line, relative to the lean/ folder. For each path, strip NEWROOT/p, OLDROOT/p and
      RECROOT/p (the recorded version); write one line per file to OUT_CHECK ("<path> equal after comment strip"
      or "<path> DIFFERS") and a table of SHA-256 values (raw and stripped, of the three versions) to OUT_TABLE.
"""
import hashlib, os, re, sys

CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
RAW_RE = re.compile(r'r(#*)"')

def strip(src):
    out = []
    ws = False          # a pending single space (from code whitespace or a removed comment)
    i, n = 0, len(src)
    def emit(s):
        nonlocal ws
        if ws and out:
            out.append(' ')
        ws = False
        out.append(s)
    while i < n:
        c = src[i]
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            ws = True
        elif src.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith('/-', i):
                    depth += 1; i += 2
                elif src.startswith('-/', i):
                    depth -= 1; i += 2
                else:
                    i += 1
            if depth:
                raise ValueError('unterminated block comment')
            ws = True
        elif c == '"' or (c == 'r' and RAW_RE.match(src, i) and not (i and (src[i-1].isalnum() or src[i-1] in "_'"))):
            m = RAW_RE.match(src, i) if c == 'r' else None
            if m:
                end = '"' + m.group(1)
                j = src.find(end, m.end())
                if j < 0:
                    raise ValueError('unterminated raw string')
                j += len(end)
            else:
                j = i + 1
                while j < n and src[j] != '"':
                    j += 2 if src[j] == '\\' else 1
                if j >= n:
                    raise ValueError('unterminated string')
                j += 1
            emit(src[i:j]); i = j
        elif c == "'" and not (i and (src[i-1].isalnum() or src[i-1] in "_'!?")) and CHAR_RE.match(src, i):
            m = CHAR_RE.match(src, i)
            emit(m.group(0)); i = m.end()
        elif c.isspace():
            ws = True; i += 1
        else:
            emit(c); i += 1
    return ''.join(out)

def sha(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest()

def selftest(here):
    got = strip(open(os.path.join(here, 'strip_fixture.lean'), encoding='utf-8').read())
    exp = open(os.path.join(here, 'strip_fixture.expected'), encoding='utf-8').read()
    if got != exp.rstrip('\n'):
        print('SELFTEST FAILED'); print(repr(got)); print(repr(exp)); sys.exit(2)
    print('selftest ok (fixture matches strip_fixture.expected)')

def main(a):
    here = os.path.dirname(os.path.abspath(__file__))
    selftest(here)
    if a[0] == 'strip':
        sys.stdout.write(strip(open(a[1], encoding='utf-8').read()) + '\n')
    elif a[0] == 'check':
        lst, newr, oldr, recr, oc, ot = a[1:7]
        paths = [l.strip() for l in open(lst) if l.strip()]
        bad = 0
        with open(oc, 'w') as fc, open(ot, 'w') as ft:
            ft.write('path\traw_new\traw_old\traw_rec\tstrip_new\tstrip_old\tstrip_rec\tverdict\n')
            for p in paths:
                raws, strs = [], []
                for root in (newr, oldr, recr):
                    t = open(os.path.join(root, p), encoding='utf-8').read()
                    raws.append(sha(t)); strs.append(sha(strip(t)))
                ok = len(set(strs)) == 1
                bad += not ok
                fc.write('%s %s\n' % (p, 'equal after comment strip' if ok else 'DIFFERS'))
                ft.write('\t'.join([p] + raws + strs + ['equal' if ok else 'DIFFERS']) + '\n')
        print('files', len(paths), 'differing', bad)
    else:
        sys.exit('usage: see the docstring')

if __name__ == '__main__':
    main(sys.argv[1:] or ['selftest'])
