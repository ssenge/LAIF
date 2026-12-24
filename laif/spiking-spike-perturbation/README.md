# How much a spike train perturbation changes the output of leaky spiking neurons

24 December 2026

A leaky integrate-and-fire neuron turns an input spike train into an output spike train. In [1] distances of spike trains are measured by the largest absolute value of the leaky sum, the Alexiewicz norm with leak. It is shown there that a perturbation ν of the input changes the output by at most ‖ν‖ + 2ϑ, where ϑ is the threshold, and by at most γ⌈‖ν‖/ϑ⌉ϑ with a constant γ between 2 and 3 for every finite leak α > 0. It is conjectured there that γ = 2 [1, Section 5.3]. We show that the output changes by less than ‖ν‖ + ϑ, and that this is the best bound for every ‖ν‖ > 0 and every finite leak α > 0. This gives γ = 2. In a feedforward network each layer then adds one threshold to the error in place of two. This is sharp for chains of neurons of every length if the neurons also have unperturbed side inputs.

| Quantity, 0 < α < ∞ | Previous best bound | Here |
|---|---|---|
| Change of the output of one neuron | at most ‖ν‖ + 2ϑ [1, Corollary 1] | less than ‖ν‖ + ϑ, and this is the supremum for every value of ‖ν‖ > 0 (Theorem 1) |
| The constant γ | 2 ≤ γ ≤ 3, conjectured to be 2 [1, Theorem 3 and Section 5.3] | γ = 2 (Corollary) |
| Feedforward network, error e_k of layer k for ϑ = 1 | e_k ≤ \|W_k\|e_{k−1} + 2, implied by [1, Corollary 1] | e_k < \|W_k\|e_{k−1} + 1 (Theorem 2) |
| Chain of L neurons with weights 1 and unperturbed side inputs, ‖ν‖ = 1 | at most 2L + 1, implied by [1, Corollary 1] | less than L + 1, and this is the supremum (Theorem 3) |

To our knowledge these results are new.

## Model

This is the model of [1]. A spike train η is a finite sum of weighted impulses a_i at times t_1 < t_2 < ..., with real a_i of any sign. For a leak α ≥ 0 let S_t(η) = Σ_{t_i ≤ t} a_i exp(−α(t − t_i)) be its leaky sum and ‖η‖ = max_t |S_t(η)|. For a real x let [x] be the integer part, rounded towards 0.

*Neuron.* The potential u starts at 0 and decays with the factor exp(−αs) during a time s. An input impulse a changes u to x = u + a. If |x| ≥ ϑ, the neuron emits at this moment an impulse [x/ϑ]ϑ, and x decreases by this value. This is the reset called reset-to-mod in [1]. After each input |u| < ϑ. The output spike train is LIF(η).

*Network.* The neurons of layer k receive the outputs of layer k − 1, weighted with the matrix W_k, and everything that belongs to one moment is passed on without delay. The input spike trains are layer 0. |W| is the matrix of absolute values.

By scaling we take ϑ = 1.

## Results

**Theorem 1.** *For all α ≥ 0 and all spike trains η and ν ≠ 0, ‖LIF(η + ν) − LIF(η)‖ < ‖ν‖ + 1. For 0 < α < ∞ and every M > 0 the supremum over all η and all ν with ‖ν‖ = M is M + 1.*

For M = 1 the value 2 is already approached in [1, Example 1].

**Corollary.** *The constant γ(α) of [1] is 2 for all 0 < α < ∞.* It is the supremum of ‖LIF(η + ν) − LIF(η)‖/⌈‖ν‖⌉. Since M + 1 ≤ 2⌈M⌉, it is at most 2, and M = 1 gives 2.

**Theorem 2.** *Perturb the input spike trains of a network by ν_1, ν_2, .... Let e_0 be the vector with the entries ‖ν_i‖. For k ≥ 1 let e_k be the vector |W_k|e_{k−1} + 1, where an entry is 0 if the same entry of |W_k|e_{k−1} is 0. Then the output of neuron i in layer k changes by less than (e_k)_i, or not at all if (e_k)_i = 0.*

So for L layers the change is at most |W_L|···|W_1|e_0 + Σ_{k=1}^{L} |W_L|···|W_{k+1}|1, where the last term of the sum is 1.

**Theorem 3.** *Let 0 < α < ∞, let w_2, ..., w_L and M be positive integers, E_1 = M + 1 and E_k = w_k E_{k−1} + 1. For every ε > 0 there is a network with a chain of L neurons, in which the first neuron receives its input with weight 1, neuron k ≥ 2 receives the output of neuron k − 1 with weight w_k, and each neuron also has a side input, and there are input spike trains, such that a perturbation ν of the input of the first neuron with ‖ν‖ = M changes the output of neuron k of the chain by more than E_k − ε, for all k at the same moment.*

Side inputs are not perturbed. They come from the input layer through neurons that only pass them on.

Status: Proof.paper, with exact tests. Not formalized in Lean.

## Proofs

**The two runs.** Let u and u′ be the potentials for the inputs η and η + ν, p = S(ν) and D = S(LIF(η + ν) − LIF(η)). Since u = S(η) − S(LIF(η)), we have D = p + u − u′. Consider an event, that is, a time at which an impulse arrives in one of the runs. Let β in (0, 1] be the decay since the last event, let D be the value after the last event and p the value of S(ν) after this event. In the first run the potential before the reset is x, and in the second run it is x + c with

 c = p − βD, and D changes to D_new = βD + [x + c] − [x].

Indeed, x′ − x = β(u′ − u) + ν_i, where ν_i = p − βp_old, and u′ − u = p_old − D.

**Theorem 1, upper bound.** The function [·] does not decrease, and in an interval of length c > 0 it grows by at most ⌈c⌉ < c + 1. If c > 0, then D_new < βD + c + 1 = p + 1 ≤ ‖ν‖ + 1. If c ≤ 0, then D_new ≤ βD. By induction D < ‖ν‖ + 1 at all times. The same argument with exchanged roles of the two runs gives −D < ‖ν‖ + 1. Between events |D| does not grow. ∎

**Which changes are possible.** For given c the input η determines x, and so the change j = [x + c] − [x]. Every j in the following list occurs for all x in some open interval:

- (a) ⌈c⌉ and ⌊c⌋,
- (b) −(N − 1) if N ≥ 1 is an integer and |c + N| < 1/2: take x near 1/2.

**Theorem 1, supremum.** Let M > 0. Start with D = 0 and a small p > 0, so that c = p and D can jump to 1 by (a). Then let time pass without any event until D = r, where r < 1 is slightly smaller than M − ⌈M⌉ + 1. This number is in (0, 1]. Now let ν bring p to M. Then c = M − r is slightly larger than the integer ⌈M⌉ − 1, and with j = ⌈c⌉ = ⌈M⌉ we get D = r + ⌈M⌉, which is close to M + 1. ∎

**Theorem 2.** The norm of a weighted sum of spike trains is at most the sum of the norms with weights |w|. So the input of neuron i of layer k is perturbed by a spike train of norm at most (|W_k|e_{k−1})_i, and Theorem 1 applies. If all changes in the inputs of a neuron are 0, its output does not change. ∎

**Theorem 3.** Let D_k be the value of D for neuron k of the chain, let p_1 = S(ν) and p_k = w_k D_{k−1} for k ≥ 2. For now we choose the jumps of each neuron freely from the list above. Let w_1 = 1 and N_k = w_1···w_k.

*The last event.* Suppose that just before a time T we have D_k = I_k − d_k with integers I_k and numbers d_k with

 0 < d_1 and w_k d_{k−1} < d_k for k ≥ 2, and all d_k < δ. (1)

At the time T let ν bring p_1 to M, and let every neuron make the jump ⌈c⌉. With d_0 = 0, c differs from d_k − w_k d_{k−1} by an integer, since M, w_k and all jumps are integers. So D_k = p_k + ⌈c⌉ − c = p_k + 1 − (d_k − w_k d_{k−1}) if δ < 1. For δ → 0 the values D_k tend to E_k. It remains to reach (1).

*Preparation.* We treat the neurons j = L, L − 1, ..., 1 in this order. Before neuron j is treated, D_k for k ≤ j is as close to 0 as we like, and D_k = I_k − d_k for k > j, with integers I_k and 0 < d_k < δ, and with w_k d_{k−1} < d_k for k > j + 1. At the start all D_k are 0.

- *Up.* Let ν bring p_1 to a value τ > 0 that is as small as we like but larger than all D_1 that occur here in absolute value. Neuron 1 makes the jump ⌈c⌉ = 1. For 2 ≤ k ≤ j the number c is close to N_k, and neuron k makes the jump N_k, which is ⌈c⌉ or ⌊c⌋. So D_k is close to N_k for k ≤ j. The neurons k > j make any jump of (a).
- *Down.* After a time that is as short as we like, let ν bring p_1 to 0. For k < j the number c is close to −N_k, and neuron k makes the jump −N_k by (a). So D_k is close to 0. For neuron j the number c is close to −N_j, and it makes the jump −(N_j − 1) by (b). So D_j is close to 1. The neurons k > j make the jump ⌊c⌋, so D_k = p_k − (c − ⌊c⌋). Since jumps are integers and the time is short, the d_k for k > j change as little as we like. So c − ⌊c⌋ = d_k − w_k d_{k−1}, where d_j is defined by D_j = 1 − d_j and is close to 0. By induction over k this gives D_k = I_k − d_k with I_j = 1 and I_k = w_k I_{k−1} ≥ 1.
- *Wait.* Let a time s_j pass without events. This multiplies all D_k by the same factor g < 1. For k ≥ j the new value of d_k is g d_k + (1 − g)I_k. With I_k = w_k I_{k−1} the differences d_k − w_k d_{k−1} for k > j are only multiplied by g and stay positive. For neuron j itself d_j becomes positive, if the changes in the steps before are small enough compared with s_j.

*Order of the choices.* First fix the times s_j, for example all equal to one number s that is so small that all d_k stay below δ. Then choose all values τ and all times between *Up* and *Down* so small compared with s that the estimates above hold in every step. The differences d_k − w_k d_{k−1} stay above a positive bound that depends only on s, L and α, so this is possible. In particular the values D_k for k < j that remain after a step are small compared with s, and after the step *Down* for neuron j − 1 we have w_j d_{j−1} < d_j. After neuron 1 we have (1).

*The side inputs.* All jumps used are possible for all x in an open interval. Neuron k receives a side input with a weight 1/n, which consists of impulses with integer values, at the times of the events. In the layers before, such impulses pass unchanged through neurons with weight 1, since an integer impulse leaves the potential at 0. So for large n the values x can be chosen in the open intervals one after the other. The chain has finitely many events, so one n is enough. Finally ‖ν‖ = M, since p_1 takes only the values τ, 0 and M at the events. ∎

## Exact tests

`sim/chain.py` builds the input spike trains of Theorem 3 in rational arithmetic, with side inputs of weight 2^−300, and then runs the chain twice from these inputs alone. For chains of up to 5 neurons with weights between 1 and 3 and M between 1 and 3, every neuron comes within 0.0006 of its bound E_k at some time and stays below it. For 5 neurons with weights 1 and M = 1 the last output changes by 5.9995, with the bound 6.

`sim/one_neuron.py` looks for large changes of one neuron with a greedy choice of the inputs, also in rational arithmetic. For ‖ν‖ ≤ 1 it finds changes up to 1.9997.

## Scope

- The reset is reset-to-mod, for which the potential after each input is below the threshold in absolute value. Other resets are not covered.
- For α = 0 and one neuron, Theorem 1 gives the bound ⌈‖ν‖⌉, which is known from [1], since D is then an integer.
- Theorem 3 is about chains with positive integer weights and unperturbed side inputs. The side inputs matter: a chain with weights 1 and no side inputs passes the output of its first neuron on unchanged. For other networks the bound of Theorem 2 can be larger than the largest possible change.
- The lower bound ‖ν‖ − 2ϑ of [1, Corollary 1] for the change of the output is not improved here.
- The results are for the worst input. They do not say how large the change is for typical inputs.
- Time is continuous, and spikes are passed on without delay.

## References

[1] B. A. Moser, M. Lunglmayr. Spiking neural networks in the Alexiewicz topology: a new perspective on analysis and error bounds. Neurocomputing, 2024. arXiv:2305.05772

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
