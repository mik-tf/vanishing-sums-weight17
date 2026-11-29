#!/bin/bash
# usage: mkgen.sh WMAX  -> writes gen_wWMAX.lean (a copy of gen.lean with WMAX set), run by lake env lean
cd "$(dirname "$0")"
sed "s/^def WMAX : Nat := .*/def WMAX : Nat := $1/" gen.lean > gen_w$1.lean
