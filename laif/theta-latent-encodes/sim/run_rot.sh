#!/bin/zsh
# rotated-basis Adam runs (section 3)
cd "$(dirname "$0")/.."
PY=python
for B in 16 256 1024; do
  $PY sim/rotadam.py c16 rot:$B 2000,2001,2002 0.003,0.006,0.01,0.02 6000 0.62 > results_rot_c16_$B.log 2>&1
done
S=2000,2001,2002
run() { $PY sim/rotadam.py "$@" > results_rot_$1_${2//:/}.log 2>&1; }
run cnn adam $S 0.0005,0.001,0.002 3000 0.70
run cnn sgd $S 0.01,0.03,0.1 3000 0.70
run cnn rot:256 $S 0.001,0.002,0.004 3000 0.70
run mlp adam $S 0.0003,0.001,0.003 3000 0.50
run mlp sgd $S 0.01,0.03,0.1 3000 0.50
run mlp rot:256 $S 0.001,0.003,0.006 3000 0.50
