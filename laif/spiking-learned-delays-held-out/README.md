# Learned against fixed delays on spoken digits, with the epoch chosen on held-out speakers

28 December 2026

In [1] a spiking network with ten synapses per neuron recognizes the Spiking Heidelberg Digits (SHD) [2] better with learned delays than with fixed random ones. SHD has no validation set, and [1] states that the test set is used to choose the epoch. A gain of learned over fixed delays with a validation part split off the training set is reported in [3] for a recurrent network whose fixed delays are all equal, and speakers are left out in turn in [4] to tune a parameter. This page measures the gain of [1], sparse connections against fixed random delays, with the epoch chosen on two training speakers that are held out.

## Result

Accuracy on the official test file in percent, mean over ten seeds with 95 % t-interval:

| Epoch chosen by | Learned delays | Fixed random delays | Gain (paired) |
|---|---|---|---|
| held-out speakers (primary) | 73.23 [71.89, 74.58] | 60.57 [58.44, 62.69] | **12.67 [10.34, 14.99]** |
| test file, as in [1] | 76.02 [74.73, 77.30] | 63.59 [61.80, 65.37] | 12.43 [10.32, 14.54] |
| last epoch | 72.75 [71.14, 74.35] | 58.97 [56.96, 60.98] | 13.78 [10.75, 16.81] |

- The gain of learned delays stays when the epoch is chosen without the test file. It is positive for each of the ten seeds (9.9 to 18.7 points).
- Choosing on the test file raises the accuracy by about 3 points in both arms. The effect on the gain is -0.24 [-1.96, 1.48].

The primary comparison, the number of runs and the analysis were fixed before the first run. One interim look after three seeds was planned as well, and nothing was changed after it.

## Setup

- 140 input channels, 10 ms steps, two hidden layers of 256 leaky integrate-and-fire neurons, 20 readout neurons, 150 epochs, the recipe of [1].
- Every neuron has exactly ten incoming synapses in all three layers.
- Learned: delays of 0 to 240 ms, trained with Gaussian kernels of shrinking width and rounded for every evaluation. Fixed: the same initial delays, rounded and never changed.
- Both arms of a seed share the synapses, initial weights, initial delays, order of the recordings and dropout masks.
- Eight of the ten training speakers are used for training. Seed s holds out one of five speaker pairs.

## Scope

- One network size, one data set and ten synapses per neuron. For fully connected layers the gain is described in [1] as slight; that case is not tested here.
- The accuracies are not comparable with those of [1], since two training speakers are left out and the implementation is a new one.
- Seeds 0 to 6 ran on an ARM processor and seeds 7 to 9 on x86, both arms of a seed always on the same machine. The mean gain is 13.63 points for the first group and 10.42 for the second.
- Each speaker pair is held out twice, so the ten differences are not fully independent. Averaged per pair (five values) the gain is 12.67 ± 3.15.
- 424 of the 2,264 test recordings come from the ten training speakers, including the held-out ones.
- On the Spiking Speech Commands, which have a validation set, a gain with sparse connections is shown in [1].

## Files

`sim/train.py` trains one run (PyTorch, one CPU thread), `sim/results.jsonl` holds the accuracies of all 20 runs in every epoch, and `python sim/analyse.py` prints the table. The data set is available from [2].

## References

[1] I. Hammouamri, I. Khalfaoui-Hassani, T. Masquelier. Learning Delays in Spiking Neural Networks using Dilated Convolutions with Learnable Spacings. ICLR 2024. arXiv:2306.17670.

[2] B. Cramer, Y. Stradmann, J. Schemmel, F. Zenke. The Heidelberg Spiking Data Sets for the Systematic Evaluation of Spiking Neural Networks. IEEE Transactions on Neural Networks and Learning Systems, 2020.

[3] L. F. Sanches Zebendo, E. Cicciarella, M. Rossi. Combining Convolution and Delay Learning in Recurrent Spiking Neural Networks. arXiv:2604.15997.

[4] B. Mészáros, J. C. Knight, T. Nowotny. Efficient event-based delay learning in spiking neural networks. Nature Communications, 2025. arXiv:2501.07331.

## Use of AI

The experiment, the code and the text were produced with Claude Opus 5.5 and 5.6.
