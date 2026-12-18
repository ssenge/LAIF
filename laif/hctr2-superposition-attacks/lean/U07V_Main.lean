import Mathlib
import HctrH
import U07Z_Main
import U07T1_Main

set_option exponentiation.threshold 1000

/-!
# Theorem 1 assembled for HCTR2, CHCTR, HCTR++ and HCTR2-TwKD

Setting. Blocks lie in a field `K` of characteristic two with `2^128` elements (`n = 128`). The
attacked function is `g = Enc + id`, whose hidden subgroup is `S_l`. Simon's procedure with known
dimension `d` draws samples with the formula law; one sample is one quantum query of the stated
block length; it stops at the first `n` at which the samples span a space of dimension `d`, and
its output is the orthogonal complement of the span.

Lean: cost model with named primitive costs. The primitives are
* `Q`: one query, which yields exactly one sample; the cost of a run is the number of samples
  (`HctrB.expectedSamples`, the expectation of the stopping time);
* `F`: the failure probability over the cipher, a counting fraction of the bad set of keys or
  permutations;
* `U`: the union bound over `t` tweaks, which costs the factor `t`.

Pieces of the project that are combined (all proved, no hypothesis of another paper is needed):
* `HctrB.theorem5`, `HctrB.lasVegas_sum_le`: `E[T] <= sum_{i<=d} 1/(1 - 2^-i - eps) <= d + 1.61 + 6 d eps`;
* `HctrE.simon_assembly`: the bridge from collision probabilities to Simon samples;
* `HctrE.thm1_hctr2`, `HctrE.hctr2_failure_le` (Proposition 7, `d = n`, `eps = 2n/2^n`);
* `HctrG.thm1_chctr_concrete` (Proposition 8, `d = 2n`, `eps = 2^-112`, the two hash keys as the
  roots of a quadratic, hence as an unordered pair);
* `HctrG.thm1_hctrpp_concrete_rec`, `HctrH.thm1_hctrpp_concrete_hash` (Proposition 9, `d = 2n`,
  `eps <= 2 / 2^(n/2)`, encryption and decryption, the keys `h_1, h_2` from the derived subkeys);
* `U07T1.thm1_twkd` (HCTR2 with a derived key, for the attacked tweak);
* `U07Z.tweak_hctr2`, `U07Z.tweak_hctr2_failure_lt`, `U07Z.tweak_chctr_failure`,
  `U07Z.tweak_pp_failure` (a fresh tweak for every query, union bound).

New in this module: `hctr2_precise` (the bound `n + 1.61 + 6 n eps` with the `eps` of Proposition 7
and its numeric consequence), the numeric bounds `num_hctr2`, `num_chctr`, `num_pp`
(each at most `d + 2`), the general bound `expected_le_add_two`, `simon_n_plus_two` (every
`n`, with the side condition `6 d eps <= 0.39`), the five claims and the assembled `theorem1`.

Covered for the multi-tweak part. For HCTR2 the full sampling statement (hidden subgroup equal for
all tweaks, per-tweak bounds, expected number of samples at most `130`) and the failure bound
`t * 2^-460 < 2^-57` for `t <= 516`. For CHCTR and HCTR++ the failure probability under a fresh
tweak for every query: below `2^-57` and below `2^-51` (`516 * 2^-61 < 2^-51`). The sampling
bound for different laws per query holds for every dimension in `U07Z.tweak_generic`.

Numbers for `n = 128`: expected queries at most `130` (HCTR2), `258` (CHCTR), `258` for
encryption and `258` for decryption (HCTR++, `516` together), `130` (HCTR2-TwKD).
-/

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF U07T1

namespace U07V

/-! ## Numeric consequences -/

/-- A fraction `A / 2^b` bound gives the same bound for every smaller exponent. -/
theorem lt_of_pow_le {A N a b : ℕ} (hab : a ≤ b) (h : A * 2 ^ b < N) : A * 2 ^ a < N :=
  lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hab)) h

/-- General side condition: if `6 d eps <= 0.39` then `d + 1.61 + 6 d eps <= d + 2`. -/
theorem expected_le_add_two {d : ℕ} {ε : ℝ} (h : 6 * (d : ℝ) * ε ≤ 39 / 100) :
    (d : ℝ) + 161 / 100 + 6 * (d : ℝ) * ε ≤ d + 2 := by linarith

/-- `n = 128`, `eps = 256 / 2^128`: `n + 1.61 + 6 n eps <= 130`. -/
theorem num_hctr2 : (128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) ≤ 130 := by norm_num

/-- `d = 256`, `eps = 2^-112`: `d + 1.61 + 6 d eps <= 258`. -/
theorem num_chctr : (256 : ℝ) + 161 / 100 + 6 * 256 * (1 / 2 ^ 112) ≤ 258 := by norm_num

/-- `d = 256`, `eps = 2 / 2^64`: `d + 1.61 + 6 d eps <= 258`. -/
theorem num_pp : (256 : ℝ) + 161 / 100 + 6 * 256 * (2 / 2 ^ 64) ≤ 258 := by norm_num

/-- Every block length: Simon's procedure with known dimension `d = D - j` needs at most `d + 2`
samples in expectation as soon as `eps <= 1/8` and `6 d eps <= 0.39`. -/
theorem simon_n_plus_two {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {D : ℕ}
    {β : Type*} [Fintype β] [DecidableEq β] (e : X ≃+ Vec D) (g : X → β) (S : AddSubgroup X)
    (j : ℕ) (hS : Nat.card S = 2 ^ j) (hinv : ∀ s ∈ S, ∀ x, g (x + s) = g x) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hε : ∀ t, t ∉ S → HctrC.collProb g t ≤ ε)
    (hsmall : 6 * ((D - j : ℕ) : ℝ) * ε ≤ 39 / 100) :
    Summable (HctrB.tailProb (bitFn e g) (D - j)) ∧
      HctrB.expectedSamples (bitFn e g) (D - j) ≤ ((D - j : ℕ) : ℝ) + 2 := by
  obtain ⟨_, h2, h3⟩ := simon_assembly e g S j hS hinv ε hε0 hε1 hε
  exact ⟨h2, h3.trans (expected_le_add_two hsmall)⟩

/-- The bound `n + 1.61 + 6 n eps` for HCTR2 with the `eps = 256 / 2^128` of Proposition 7 (on
a permutation with `Delta < 2n`). -/
theorem hctr2_precise {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) (π : Equiv.Perm K) (k : HCTR2Key K 1) (hπ : ⇑π = k.E)
    (hX : Function.Injective (fun S => k.X S 0)) (hΔ : HctrC.deltaMax π < 2 * 128)
    (e : (K × (Fin 1 → K)) ≃+ Vec 256) :
    HctrB.expectedSamples (bitFn e (HctrC.gp k)) 128 ≤
      (128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) := by
  have hε : ∀ t, t ∉ S2 k → HctrC.collProb (HctrC.gp k) t ≤ (256 : ℝ) / 2 ^ 128 := by
    rintro ⟨a, δ⟩ ht
    have hu : a + k.lam δ ≠ 0 := by
      intro h
      apply ht
      rw [mem_S2]
      exact ⟨δ, by rw [CharTwo.add_eq_zero] at h; rw [h]⟩
    have h1 := HctrC.prop7_prob k hX a δ hu
    have h2 : (HctrC.deltaMax k.E : ℝ) ≤ 256 := by
      rw [← hπ]; exact_mod_cast hΔ.le
    have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
    rw [hc] at h1
    refine h1.trans ?_
    gcongr
  have hS : Nat.card (S2 k) = 2 ^ 128 := by rw [card_S2, hcard, pow_one]
  obtain ⟨_, _, h3⟩ := simon_assembly e (HctrC.gp k) (S2 k) 128 hS (gp_invariant k)
    (256 / 2 ^ 128) (by positivity) (by norm_num) hε
  refine h3.trans (le_of_eq ?_)
  norm_num

/-! ## The claims -/

/-- **HCTR2 (Proposition 7, `d = n = 128`).** The permutations with `Delta >= 2n` are a fraction
below `2^-460`, hence below `2^-57`. For every other permutation and every bit identification the
output of Simon's procedure is exactly the hidden subgroup `S`, the expected number of queries is
at most `n + 1.61 + 6 n eps` with `eps = 256/2^128`, which is at most `n + 2 = 130`, and every
`(a, delta) in S` with `delta != 0` gives the POLYVAL key `w = a / delta`. -/
def Hctr2Claim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ((univ.filter fun π : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax π).card * 2 ^ 460 <
      Fintype.card (Equiv.Perm K)) ∧
  ((univ.filter fun π : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax π).card * 2 ^ 57 <
      Fintype.card (Equiv.Perm K)) ∧
  ∀ (π : Equiv.Perm K) (w : K) (k : HCTR2Key K 1), (⇑π = k.E) → k.lam = lamPoly 1 w →
    Function.Injective (fun S => k.X S 0) → HctrC.deltaMax π < 2 * 128 →
    ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
      (∀ (n : ℕ) (v : Fin n → Vec 256), (∀ i, simonProb (bitFn e (HctrC.gp k)) (v i) ≠ 0) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
        ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S2 k) ∧
      Summable (HctrB.tailProb (bitFn e (HctrC.gp k)) 128) ∧
      HctrB.expectedSamples (bitFn e (HctrC.gp k)) 128 ≤
        (128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) ∧
      ((128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) ≤ 130) ∧
      (∃ s ∈ S2 k, s.2 0 ≠ 0) ∧ (∀ s ∈ S2 k, s.2 0 ≠ 0 → w = s.1 / s.2 0)

theorem hctr2_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) : Hctr2Claim K hcard := by
  unfold Hctr2Claim
  refine ⟨(thm1_hctr2 hcard).1, hctr2_failure_le hcard, ?_⟩
  intro π w k hπ hlam hX hΔ e
  obtain ⟨o, s, _, ex, hr⟩ := (thm1_hctr2 hcard).2 π w k hπ hlam hX hΔ e
  exact ⟨o, s, hctr2_precise hcard π k hπ hX hΔ e, num_hctr2, ex, hr⟩

/-- **CHCTR (Proposition 8, `d = 2n = 256`).** For an injective map `f` from the cipher value at
zero to the hash point, the pairs of permutations in the bad set are a fraction below `2^-127`,
hence below `2^-57`. Outside it the two hash keys differ, the output of Simon's procedure is
exactly `S_C`, the expected number of queries is at most `2n + 2 = 258` (`d + 1.61 + 6 d eps <= 258`
for `eps = 2^-112`), and every `s = (a, delta) in S_C` with `delta_0 != 0` gives the two keys as the
roots of `X^2 + (delta_1/delta_0) X + a/delta_0`, that is as an unordered pair. -/
def ChctrClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) (f : K → K) (_hf : Function.Injective f) : Prop :=
  ((HctrC.badC (HctrG.WConc f)).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
  ((HctrC.badC (HctrG.WConc f)).card * 2 ^ 57 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
  ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
    w1 = f (π1 0) → w2 = f (π2 0) →
    k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC (HctrG.WConc f) →
    (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
    ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
      w1 ≠ w2 ∧
      (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (HctrC.gC k1 k2)) (v i) ≠ 0) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
        ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ SC k1 k2) ∧
      Summable (HctrB.tailProb (bitFn e (HctrC.gC k1 k2)) 256) ∧
      HctrB.expectedSamples (bitFn e (HctrC.gC k1 k2)) 256 ≤ 258 ∧
      ((256 : ℝ) + 161 / 100 + 6 * 256 * (1 / 2 ^ 112) ≤ 258) ∧
      (∃ s ∈ SC k1 k2, s.2 0 ≠ 0) ∧
      (∀ s ∈ SC k1 k2, s.2 0 ≠ 0 → ∀ X : K,
        X ^ 2 + (s.2 1 / s.2 0) * X + s.1 / s.2 0 = 0 ↔ X = w1 ∨ X = w2)

theorem chctr_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) {f : K → K} (hf : Function.Injective f) :
    ChctrClaim K hcard f hf := by
  unfold ChctrClaim
  have H := HctrG.thm1_chctr_concrete hcard hf
  refine ⟨H.1, lt_of_pow_le (by norm_num) H.1, ?_⟩
  intro π1 π2 w1 w2 k1 k2 h1 h2 hw1 hw2 hl1 hl2 hbad hX1 hX2 e
  obtain ⟨hne, o, s, hE, ex, hr⟩ :=
    H.2 π1 π2 w1 w2 k1 k2 h1 h2 hw1 hw2 hl1 hl2 hbad hX1 hX2 e
  exact ⟨hne, o, s, hE, num_chctr, ex, hr⟩

/-- **HCTR++ (Proposition 9, `d = 2n = 256`).** The keys with `eps > 2 / 2^64` are a fraction at
most `4 / 2^64 + 1 / 2^900 <= 2^-61`. For every other key and every bit identification, for
encryption and for decryption, the output of Simon's procedure is exactly the hidden subgroup
(`S_1`, respectively `S_1` of the exchanged key), with at most `2n + 2 = 258` expected queries each
(`d + 1.61 + 6 d eps <= 258` for `eps = 2 / 2^64`), and the derived hash keys are read off any
`s = (a, delta) in S_1` with `delta_0 != 0`. -/
def PPClaim (K F : Type) [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (_hM : M.Good)
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ((((Finset.univ.filter fun ω : Omega K => 2 / (2 : ℝ) ^ 64 < epsF ι M ω).card : ℕ) : ℝ)
        / Fintype.card (Omega K) ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) ∧
  ((4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 61) ∧
  (∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
    ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
      ((∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gpp (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω)) ∧
        Summable (HctrB.tailProb (bitFn e (gpp (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gpp (keyOf ι M ω))) 256 ≤ 258) ∧
      ((∀ (n : ℕ) (v : Fin n → Vec 384),
          (∀ i, simonProb (bitFn e (gppDec (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔
            e.symm t ∈ S1 (keyOf ι M ω).swap) ∧
        Summable (HctrB.tailProb (bitFn e (gppDec (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gppDec (keyOf ι M ω))) 256 ≤ 258)) ∧
  ((256 : ℝ) + 161 / 100 + 6 * 256 * (2 / 2 ^ 64) ≤ 258) ∧
  (∀ ω : Omega K,
    (∃ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0) ∧
    (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
      ι.symm (sF ι M ω 0, sF ι M ω 1) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ)) ∧
    (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
      ι.symm (sF ι M ω 2, sF ι M ω 3) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ)))

theorem pp_claim {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (hM : M.Good)
    (hcard : Fintype.card K = 2 ^ 128) : PPClaim K F ι M hM hcard := by
  unfold PPClaim
  have H := HctrG.thm1_hctrpp_concrete_rec ι M hM hcard
  have H2 := HctrH.thm1_hctrpp_concrete_hash ι M hM hcard
  exact ⟨H.2.2.1, HctrE.pp_numeric,
    fun ω hω e => ⟨H.2.2.2.1 ω hω e, H.2.2.2.2.1 ω hω e⟩, num_pp, H2.2⟩

/-- **HCTR2-TwKD (derived key, attacked tweak).** For a pool of `m >= 1` injective key blocks, the
pairs (master key, ideal cipher) in the bad set are a fraction below `2^-126`, hence below
`2^-57`. Outside it, for the inner HCTR2 instance, the output is exactly the hidden subgroup, the
expected number of queries is at most `n + 1.61 + 6 n eps <= n + 2 = 130`, and the POLYVAL key is
`w = a / delta`. -/
def TwkdClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin m → K), Function.Injective a →
    (open Classical in
      (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) => BadD a ω).card *
        2 ^ 126 < Fintype.card ((Fin m → K) × ((Fin m → K) → Equiv.Perm K))) ∧
    (open Classical in
      (univ.filter fun ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K) => BadD a ω).card *
        2 ^ 57 < Fintype.card ((Fin m → K) × ((Fin m → K) → Equiv.Perm K))) ∧
    ∀ ω : (Fin m → K) × ((Fin m → K) → Equiv.Perm K), ¬ BadD a ω →
      ∀ (w : K) (k : HCTR2Key K 1), (⇑(ω.2 (derive a ω.1 (ω.2 ω.1))) = k.E) →
      k.lam = lamPoly 1 w → Function.Injective (fun S => k.X S 0) →
      ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
        (∀ (n : ℕ) (v : Fin n → Vec 256), (∀ i, simonProb (bitFn e (HctrC.gp k)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S2 k) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gp k)) 128) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gp k)) 128 ≤
          (128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) ∧
        ((128 : ℝ) + 161 / 100 + 6 * 128 * (256 / 2 ^ 128) ≤ 130) ∧
        (∃ s ∈ S2 k, s.2 0 ≠ 0) ∧ (∀ s ∈ S2 k, s.2 0 ≠ 0 → w = s.1 / s.2 0)

theorem twkd_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) : TwkdClaim K hcard := by
  unfold TwkdClaim
  intro m hm a ha
  obtain ⟨h1, h2⟩ := U07T1.thm1_twkd hcard hm a ha
  refine ⟨h1, lt_of_pow_le (by norm_num) h1, ?_⟩
  intro ω hω w k hπ hlam hX e
  obtain ⟨o, s, _, ex, hr⟩ := h2 ω hω w k hπ hlam hX e
  refine ⟨o, s, hctr2_precise hcard _ k hπ hX ?_ e, num_hctr2, ex, hr⟩
  by_contra h
  exact hω (Or.inr (not_lt.1 h))

section Tweak
open Classical

/-- **A fresh tweak for every query, HCTR2 and CHCTR.** The permutation of query `m` is uniform for
each fixed `m < t`, with no assumption on the joint law, and the hash map is the same for all
tweaks. (1) The hidden subgroup is the same for all tweaks; the probability that some query has a
permutation with `Delta >= 2n` is at most `t * 2^-460`; if all good events hold, each sample lies
in a subspace of `S^perp` of dimension `j < 128` with probability at most `2^(j-128) + 256/2^128`,
samples spanning dimension `128` have orthogonal complement `S`, and the expected number of
samples among the first `t` is at most `130`. (2) For `t <= 516` the total failure probability is
below `2^-57`. (3) The same for CHCTR with a pair of permutations per query. -/
def TweakClaim (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  (∀ (w : K) (t : ℕ) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      (π : Ω → ℕ → Equiv.Perm K),
    (∀ m, m < t → ∀ B : Finset (Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K) =
        B.card * Fintype.card Ω) →
    ∀ (k : Ω → ℕ → HCTR2Key K 1), (∀ ω m, ⇑(π ω m) = (k ω m).E) →
      (∀ ω m, (k ω m).lam = lamPoly 1 w) →
      (∀ ω m, Function.Injective (fun S => (k ω m).X S 0)) →
    (∀ ω m m', HctrE.S2 (k ω m) = HctrE.S2 (k ω m')) ∧
    (((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈
        (univ.filter fun p : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax p)).card : ℝ) /
        Fintype.card Ω ≤ t * (1 / 2 ^ 460)) ∧
    ∀ ω, (∀ m, m < t → HctrC.deltaMax (π ω m) < 2 * 128) →
      ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
        (∀ m, m < t → ∀ Y : Submodule (ZMod 2) (Vec 256),
          Y ≤ HctrB.perpSub (HctrE.bitSub e (HctrE.S2 (k ω 0))) → ∀ j : ℕ,
          Module.finrank (ZMod 2) Y = j → j < 128 →
          ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb (HctrE.bitFn e (HctrC.gp (k ω m))) y ≤
            (2 : ℝ) ^ ((j : ℤ) - (128 : ℕ)) + 256 / 2 ^ 128) ∧
        (∀ (n : ℕ) (v : Fin n → Vec 256),
          (∀ i : Fin n, simonProb (HctrE.bitFn e (HctrC.gp (k ω (i : ℕ)))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
          ∀ u, u ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔
            e.symm u ∈ HctrE.S2 (k ω 0)) ∧
        ∑ n ∈ range t, U07Z.tailProbSeq
          (fun m => simonProb (HctrE.bitFn e (HctrC.gp (k ω m)))) 128 n ≤ 130) ∧
  (∀ (t : ℕ), t ≤ 516 → ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      (π : Ω → ℕ → Equiv.Perm K),
    (∀ m, m < t → ∀ B : Finset (Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K) =
        B.card * Fintype.card Ω) →
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈
        (univ.filter fun p : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax p)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 57) ∧
  (∀ (f : K → K), Function.Injective f → ∀ (t : ℕ), t ≤ 516 → ∀ (Ω : Type) [Fintype Ω]
      [DecidableEq Ω] [Nonempty Ω] (π : Ω → ℕ → Equiv.Perm K × Equiv.Perm K),
    (∀ m, m < t → ∀ B : Finset (Equiv.Perm K × Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K × Equiv.Perm K) =
        B.card * Fintype.card Ω) →
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈ HctrC.badC (HctrG.WConc f)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 57)

theorem tweak_claim {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) : TweakClaim K hcard := by
  unfold TweakClaim
  refine ⟨?_, ?_, ?_⟩
  · intro w t Ω _ _ _ π hunif k hk hlam hX
    exact U07Z.tweak_hctr2 hcard w t π hunif k hk hlam hX
  · intro t ht Ω _ _ _ π hunif
    exact U07Z.tweak_hctr2_failure_lt hcard t ht π hunif
  · intro f hf t ht Ω _ _ _ π hunif
    exact U07Z.tweak_chctr_failure hcard hf t ht π hunif

/-- **A fresh tweak for every query, HCTR++.** The key randomness of query `m` is uniform for each
fixed `m < t`. The probability that some query has `eps > 2 / 2^64` is below `2^-51` for `t <= 516`
(one query costs at most `2^-61`, and `516 * 2^-61 < 2^-51`). -/
def TweakPPClaim (K F : Type) [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (_hM : M.Good)
    (_hcard : Fintype.card K = 2 ^ 128) : Prop :=
  ((516 : ℝ) * (1 / 2 ^ 61) < 1 / 2 ^ 51) ∧
  ∀ (t : ℕ), t ≤ 516 → ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      (ω' : Ω → ℕ → HctrF.Omega K),
    (∀ m, m < t → ∀ B : Finset (HctrF.Omega K),
      (univ.filter fun ω => ω' ω m ∈ B).card * Fintype.card (HctrF.Omega K) =
        B.card * Fintype.card Ω) →
    ((univ.filter fun ω => ∃ m, m < t ∧ ω' ω m ∈
        (univ.filter fun x : HctrF.Omega K => 2 / (2 : ℝ) ^ 64 < HctrF.epsF ι M x)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 51

theorem tweak_pp_claim {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]
    [Field F] [CharP F 2] (ι : F ≃+ K × K) (M : HctrF.Model K F) (hM : M.Good)
    (hcard : Fintype.card K = 2 ^ 128) : TweakPPClaim K F ι M hM hcard := by
  unfold TweakPPClaim
  refine ⟨by norm_num, ?_⟩
  intro t ht Ω _ _ _ ω' hunif
  exact U07Z.tweak_pp_failure ι M hM hcard t ht ω' hunif

end Tweak

/-! ## The assembled statement -/

/-- **Theorem 1.** Let `K` be a field of characteristic two with `2^128` elements.
(a) HCTR2: Simon's procedure recovers the POLYVAL key with at most `n + 1.61 + 6 n eps <= n + 2`
expected queries on every permutation with `Delta < 2n`; the failure fraction is below `2^-460`,
hence below `2^-57`. (b) CHCTR: both POLYVAL keys as an unordered pair, at most `2n + 2` expected
queries, failure below `2^-127`. (c) HCTR++ over a block ring `K'` and a field `F` of `2^256`
elements: both hash keys, at most `2n + 2` expected queries for encryption and `2n + 2` for
decryption, failure at most `2^-61`. (d) HCTR2-TwKD for the attacked tweak: the POLYVAL key with at
most `n + 2` expected queries, failure below `2^-126`. (e) A fresh tweak for every query: the
union bound over at most `516` tweaks gives failure below `2^-57` for HCTR2 and CHCTR and below
`2^-51` for HCTR++. -/
theorem theorem1 (K : Type) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 2 ^ 128) (f : K → K) (hf : Function.Injective f)
    (K' F : Type) [CommRing K'] [CharP K' 2] [Fintype K'] [DecidableEq K'] [Field F]
    [CharP F 2] (hcard' : Fintype.card K' = 2 ^ 128) (ι : F ≃+ K' × K')
    (M : HctrF.Model K' F) (hM : M.Good) :
    Hctr2Claim K hcard ∧ ChctrClaim K hcard f hf ∧ PPClaim K' F ι M hM hcard' ∧
      TwkdClaim K hcard ∧ TweakClaim K hcard ∧ TweakPPClaim K' F ι M hM hcard' :=
  ⟨hctr2_claim hcard, chctr_claim hcard hf, pp_claim ι M hM hcard', twkd_claim hcard,
    tweak_claim hcard, tweak_pp_claim ι M hM hcard'⟩

/-! ## Non-vacuity and failing cases -/

/-- Over the field with `2^128` elements the claims for HCTR2, CHCTR with `f = id`, HCTR2-TwKD
and the multi-tweak statements hold, and their hypotheses are met together by some permutations
and keys. -/
theorem theorem1_content :
    (Hctr2Claim F128 card_F128 ∧ ChctrClaim F128 card_F128 id Function.injective_id ∧
      TwkdClaim F128 card_F128 ∧ TweakClaim F128 card_F128) ∧
    (∃ (π : Equiv.Perm F128) (w : F128) (k : HCTR2Key F128 1), (⇑π = k.E) ∧
      k.lam = lamPoly 1 w ∧ Function.Injective (fun S => k.X S 0) ∧
      HctrC.deltaMax π < 2 * 128 ∧ Nonempty ((F128 × (Fin 1 → F128)) ≃+ Vec 256) ∧
      (∃ s ∈ S2 k, s.2 0 ≠ 0)) ∧
    (∃ (π1 π2 : Equiv.Perm F128) (k1 k2 : HCTR2Key F128 2), (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧
      k1.lam = lamPoly 2 (id (π1 0)) ∧ k2.lam = lamPoly 2 (id (π2 0)) ∧
      (π1, π2) ∉ HctrC.badC (HctrG.WConc id) ∧
      (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧ π1 0 ≠ π2 0) :=
  ⟨⟨hctr2_claim card_F128, chctr_claim card_F128 Function.injective_id, twkd_claim card_F128,
      tweak_claim card_F128⟩,
    thm1_hctr2_content, (HctrG.thm1_chctr_concrete_content card_F128).2.2⟩

/-- Failing case 1 (the side condition on `eps`): for `n = 128` and `eps = 1/8` the bound
`n + 1.61 + 6 n eps` exceeds `n + 2`, so the consequence `n + 2` needs `6 n eps <= 0.39`. -/
theorem num_fails_large_eps : ¬ ((128 : ℝ) + 161 / 100 + 6 * 128 * (1 / 8) ≤ 128 + 2) := by
  norm_num

/-- Failing case 2 (CHCTR with equal hash keys): if `f (π1 0) = f (π2 0)` the pair lies in the bad
set, so the hypothesis of `ChctrClaim` cannot hold with `w1 = w2`. -/
theorem chctr_equal_keys_bad {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (f : K → K) (π1 π2 : Equiv.Perm K) (h : f (π1 0) = f (π2 0)) :
    (π1, π2) ∈ HctrC.badC (HctrG.WConc f) := by
  simp only [HctrC.badC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr h))

/-- Failing case 3 (CHCTR with equal hash keys): for equal keys the sum of the two hash maps is
not surjective, so the hidden subgroup has more than `2^128` elements and the dimension `2n` of
the claim is not the dimension of the hidden space. -/
theorem chctr_equal_keys_not_surj {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] (w : K)
    (k1 k2 : HCTR2Key K 2) (h1 : k1.lam = lamPoly 2 w) (h2 : k2.lam = lamPoly 2 w) :
    ¬ Function.Surjective (k1.lam + k2.lam) :=
  not_surj_of_eq w k1 k2 h1 h2

end U07V
