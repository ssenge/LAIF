#!/bin/zsh
# latent optimisation runs on the 14,666-weight CNN (target 62% test accuracy); needs results/tokgain_<seed>.json from lopt_tokgain.py for randGT
cd "$(dirname "$0")/.."
S=2000,2001,2002,2003,2004; T=2000,2001,2002
python sim/lopt_latent.py adam $S 0.003,0.006,0.01 8000 0.62
python sim/lopt_latent.py sgd $T 0.01,0.03,0.1,0.3 8000 0.62
python sim/lopt_latent.py adamb95 $T 0.003,0.006,0.01 8000 0.62
RANDG_GAIN=0.07 python sim/lopt_latent.py randG $T 0.01,0.03,0.1,0.3 5000 0.62
python sim/lopt_tokgain.py 2000,2001,2002
python sim/lopt_latent.py randGT $T 0.03,0.1,0.3 5000 0.62
python sim/lopt_latent.py theta $T 0.01,0.03,0.1 5000 0.62
python sim/lopt_pull.py 2000
