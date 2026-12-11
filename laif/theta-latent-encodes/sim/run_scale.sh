#!/bin/zsh
# usage: run_scale.sh <200M|1B|3Bbf>; runs the permutation, merging and interpolation tests for one Theta size (3Bbf = bfloat16 copy of the 3B checkpoint)
cd "$(dirname "$0")/.."
export THETA_SIZE=$1; [ "$1" = 3Bbf ] && export THETA_FP16=1
for e in exp1a exp2 exp3; do python sim/$e.py > results_${e}_$1.log 2>&1; done
