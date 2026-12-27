#!/bin/zsh
# all box runs of Lemmas 9 and 10
cd ${0:h}; clang++ -O2 -std=c++17 -ffp-contract=off boxes6.cpp -o boxes6 || exit 1
r(){ ./boxes6 "$@" 0.2012 1.42 0 || echo FAIL }
for m in "4 1 1" "1 4 1" "1 1 4" "3 2 1" "3 1 2" "2 3 1" "1 3 2" "1 2 3" "2 1 3" "2 2 2"; do r ${=m} v; done
for m in "5 1 0" "4 2 0" "3 3 0"; do r ${=m} e; r ${=m} g; done
