#!/usr/bin/env python3
"""T10: close the `sorry` bodies of Statement.lean with the proofs of VSCert.Final and import it.
Theorem TEXTS are untouched (only `by sorry` bodies and one import line change); run once,
after which the sha256 of the statement lines (not the file) is the frozen comparison.
usage: statement_t10.py VanishingSums/Statement.lean"""
import sys
p = sys.argv[1]; s = open(p).read()
s = s.replace('import VanishingSums.P34\n', 'import VanishingSums.P34\nimport VSCert.Final\n', 1)
for n, args in [('N17_eq', ''), ('classes17_weight', ''), ('classes17_length', ''),
                ('classes17_sound', ' ζ hζ'), ('classes17_distinct', ' ζ hζ'), ('classes17_complete', ' ζ hζ')]:
    i = s.index('theorem %s ' % n)
    j = s.index('sorry', i)
    k = s.index('\n\n', i) if n not in ('N17_eq', 'classes17_weight') else s.index('\n', i)
    seg = s[i:k]
    assert seg.rstrip().endswith('sorry'), n
    new = seg.rstrip()[:-len('sorry')].rstrip()
    if new.endswith(':= by'): new = new[:-len(':= by')] + ':='
    new = new + ' VSCert.%s\'%s' % (n, args)
    s = s[:i] + new + s[k:]
open(p, 'w').write(s)
