import Mathlib
import HctrE
import HctrF
import HctrG

/-!
# Concrete hash-key step for CHCTR and concrete key recovery for HCTR++

(1) CHCTR. The polynomial hash of a block cipher with hash key `h = E(0)` evaluates at the point
`w = h * (x^n)⁻¹`, where `x` is a fixed nonzero field element and `n = 128` (the step `h = w x^n`).
In the ideal cipher model the two hash points of the cascade are `w_i = π_i(0) * (x^128)⁻¹`, with
`π₁, π₂` independent uniform permutations. The event that the two hash points coincide is
`{π₁(0) * (x^128)⁻¹ = π₂(0) * (x^128)⁻¹}`. Its probability is exactly `1 / 2^128` (the two values of
the permutations at `0` coincide), and Theorem 1 for CHCTR follows with no abstract predicate:
the hash keys of the two layers are read off as `h_i = w_i x^128 = π_i(0)`.

(2) HCTR++. The hash key `w₁` recovered from a nonzero element of `S_1` equals
`ι⁻¹(s₀, s₁) * ξ`, where `(s₀, s₁)` are the first two subkeys derived from the master key; the
recovery formula is stated for this concrete value, for encryption and decryption.
-/
namespace HctrH
open Finset HctrE HctrG SimonHCTR SimonHCTR.Simon

section CHCTR
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The hash point of a cipher with hash key `h` : `w = h * (x^n)⁻¹`. -/
def hashPoint (x : K) (n : ℕ) (h : K) : K := h * (x ^ n)⁻¹

/-- The hash key of a hash point: `h = w * x^n`. -/
lemma hashPoint_inv {x : K} (hx : x ≠ 0) (n : ℕ) (h : K) : hashPoint x n h * x ^ n = h := by
  unfold hashPoint; field_simp

lemma hashPoint_injective {x : K} (hx : x ≠ 0) (n : ℕ) : Function.Injective (hashPoint x n) := by
  intro a b hab
  have := congrArg (· * x ^ n) hab
  simpa [hashPoint_inv hx] using this

/-- The event that the two hash points coincide, in the ideal cipher model:
`π₁(0) * (x^n)⁻¹ = π₂(0) * (x^n)⁻¹`. -/
def WHash (x : K) (n : ℕ) (p q : Equiv.Perm K) : Prop := hashPoint x n (p 0) = hashPoint x n (q 0)

instance (x : K) (n : ℕ) (p q : Equiv.Perm K) : Decidable (WHash x n p q) :=
  inferInstanceAs (Decidable (hashPoint x n (p 0) = hashPoint x n (q 0)))

lemma WHash_iff {x : K} (hx : x ≠ 0) (n : ℕ) (p q : Equiv.Perm K) :
    WHash x n p q ↔ p 0 = q 0 := (hashPoint_injective hx n).eq_iff

/-- Probability bound for the event of coincident hash points. -/
theorem hW_hash (hcard : Fintype.card K = 2 ^ 128) {x : K} (hx : x ≠ 0) :
    (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WHash x 128 p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K) :=
  hW_conc hcard (hashPoint_injective hx 128)

/-- **Theorem 1 for CHCTR, concrete hash.** For a nonzero field element `x`, the hash points of the
two layers are `w_i = π_i(0) * (x^128)⁻¹`. Neither `hW` nor `hWs` is assumed, and the roots of the
recovered quadratic are exactly the hash points, equivalently `X * x^128 ∈ {π₁ 0, π₂ 0}`. -/
theorem thm1_chctr_hash (hcard : Fintype.card K = 2 ^ 128) {x : K} (hx : x ≠ 0) :
    ((HctrC.badC (WHash x 128)).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
    ∀ (π1 π2 : Equiv.Perm K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
      k1.lam = lamPoly 2 (hashPoint x 128 (k1.E 0)) →
      k2.lam = lamPoly 2 (hashPoint x 128 (k2.E 0)) →
      (π1, π2) ∉ HctrC.badC (WHash x 128) →
      (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
      ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
        π1 0 ≠ π2 0 ∧
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (HctrC.gC k1 k2)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ SC k1 k2) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gC k1 k2)) 256) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gC k1 k2)) 256 ≤ 258 ∧
        (∃ s ∈ SC k1 k2, s.2 0 ≠ 0) ∧
        (∀ s ∈ SC k1 k2, s.2 0 ≠ 0 → ∀ X : K,
          X ^ 2 + (s.2 1 / s.2 0) * X + s.1 / s.2 0 = 0 ↔
            X * x ^ 128 = π1 0 ∨ X * x ^ 128 = π2 0) := by
  have H := thm1_chctr_concrete hcard (hashPoint_injective hx 128)
  refine ⟨H.1, ?_⟩
  intro π1 π2 k1 k2 h1 h2 hl1 hl2 hbad hX1 hX2 e
  have hk1 : k1.E 0 = π1 0 := by rw [← h1]
  have hk2 : k2.E 0 = π2 0 := by rw [← h2]
  rw [hk1] at hl1
  rw [hk2] at hl2
  obtain ⟨a, b, c, d, f, g⟩ := H.2 π1 π2 (hashPoint x 128 (π1 0)) (hashPoint x 128 (π2 0)) k1 k2
    h1 h2 rfl rfl hl1 hl2 hbad hX1 hX2 e
  refine ⟨fun h => a (congrArg _ h), b, c, d, f, fun s hs h0 X => ?_⟩
  rw [g s hs h0 X]
  have hxn : x ^ 128 ≠ 0 := pow_ne_zero _ hx
  constructor
  · rintro (h | h)
    · left; rw [h]; exact hashPoint_inv hx 128 _
    · right; rw [h]; exact hashPoint_inv hx 128 _
  · rintro (h | h)
    · left; rw [← hashPoint_inv hx 128 (π1 0)] at h; exact mul_right_cancel₀ hxn h
    · right; rw [← hashPoint_inv hx 128 (π2 0)] at h; exact mul_right_cancel₀ hxn h

/-- Non-vacuity: for every nonzero `x` the size hypothesis holds and all other hypotheses are met
together by some pair of permutations with `π₁ 0 ≠ π₂ 0`. -/
theorem thm1_chctr_hash_content (hcard : Fintype.card K = 2 ^ 128) {x : K} (hx : x ≠ 0) :
    (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WHash x 128 p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K) ∧
    ∃ (π1 π2 : Equiv.Perm K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧
      k1.lam = lamPoly 2 (hashPoint x 128 (k1.E 0)) ∧
      k2.lam = lamPoly 2 (hashPoint x 128 (k2.E 0)) ∧
      (π1, π2) ∉ HctrC.badC (WHash x 128) ∧
      (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧
      π1 0 ≠ π2 0 := by
  refine ⟨hW_hash hcard hx, ?_⟩
  have h := (thm1_chctr_hash hcard hx).1
  have hex : ∃ p : Equiv.Perm K × Equiv.Perm K, p ∉ HctrC.badC (WHash x 128) := by
    by_contra hcon
    push Not at hcon
    have : HctrC.badC (WHash x 128) = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at h
    have hP : 0 < Fintype.card (Equiv.Perm K × Equiv.Perm K) := Fintype.card_pos
    have h2 : Fintype.card (Equiv.Perm K × Equiv.Perm K) * 1 ≤
        Fintype.card (Equiv.Perm K × Equiv.Perm K) * 2 ^ 127 :=
      Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  obtain ⟨⟨π1, π2⟩, hp⟩ := hex
  refine ⟨π1, π2,
    { E := π1, Einv := π1.symm, L := 0, X := fun S _ => π1 (S + 1), c := 0,
      lam := lamPoly 2 (hashPoint x 128 (π1 0)) },
    { E := π2, Einv := π2.symm, L := 0, X := fun S _ => π2 (S + 1), c := 0,
      lam := lamPoly 2 (hashPoint x 128 (π2 0)) }, rfl, rfl, rfl, rfl, hp,
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro h0
  apply hp
  simp only [HctrC.badC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr ((WHash_iff hx 128 π1 π2).2 h0)))

/-- Without `x ≠ 0` the size hypothesis fails: for `x = 0` all hash points are `0`, the event is
everything. -/
theorem hW_hash_fails_zero (hcard : Fintype.card K = 2 ^ 128) :
    ¬ ((univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WHash (0 : K) 128 p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K)) := by
  have := hW_fails_const hcard (0 : K)
  have e : ∀ p q : Equiv.Perm K, WHash (0 : K) 128 p q ↔ WConc (fun _ => (0 : K)) p q := by
    intro p q; simp [WHash, WConc, hashPoint]
  simpa [e] using this

end CHCTR

section PP
open HctrF
variable {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F] [CharP F 2]
  (ι : F ≃+ K × K) (M : HctrF.Model K F)

/-- The first hash key of HCTR++ is `ι⁻¹(s₀, s₁)` (from the derived subkeys) and `w₁` is its product
with `ξ`. -/
lemma w1F_eq (ω : Omega K) : w1F ι M ω = ι.symm (sF ι M ω 0, sF ι M ω 1) * M.ξ := rfl

lemma w2F_eq (ω : Omega K) : w2F ι M ω = ι.symm (sF ι M ω 2, sF ι M ω 3) * M.ξ := rfl

/-- Concrete key recovery for HCTR++: a nonzero element `s = (a, δ)` of `S_1` gives the derived hash
keys `h₁ = ι⁻¹(s₀, s₁) = ι⁻¹(a, 0) / (ι⁻¹(δ) ξ)` and, for the exchanged key, `h₂`. -/
theorem recover_hash_keys (hM : M.Good) (ω : Omega K) :
    (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
      ι.symm (sF ι M ω 0, sF ι M ω 1) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ)) ∧
    (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
      ι.symm (sF ι M ω 2, sF ι M ω 3) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ)) := by
  have hξ := hM.ξ_ne
  obtain ⟨r1, r2⟩ := recover_concrete ι M ω
  refine ⟨fun s hs h0 => ?_, fun s hs h0 => ?_⟩
  · have := r1 s hs h0
    rw [w1F_eq] at this
    have h5 : ι.symm (s.2 0) ≠ 0 := by
      intro h; apply h0; simpa using congrArg ι h
    rw [eq_div_iff (mul_ne_zero h5 hξ)]
    rw [eq_div_iff h5] at this
    rw [← this]; ring
  · have := r2 s hs h0
    rw [w2F_eq] at this
    have h5 : ι.symm (s.2 0) ≠ 0 := by
      intro h; apply h0; simpa using congrArg ι h
    rw [eq_div_iff (mul_ne_zero h5 hξ)]
    rw [eq_div_iff h5] at this
    rw [← this]; ring

/-- Without `s.2 0 ≠ 0` the formula for `h₁` fails: `0 ∈ S_1`, and it would give `h₁ = 0`, but
`h₁ ≠ 0`. -/
theorem recover_hash_fails (hM : M.Good) (ω : Omega K) :
    (0 : K × (Fin 1 → K × K)) ∈ S1 (keyOf ι M ω) ∧
      ¬ (ι.symm (sF ι M ω 0, sF ι M ω 1) =
        ι.symm ((0 : K × (Fin 1 → K × K)).1, 0) /
          (ι.symm ((0 : K × (Fin 1 → K × K)).2 0) * M.ξ)) := by
  refine ⟨(S1 (keyOf ι M ω)).zero_mem, ?_⟩
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, zero_mul, div_zero]
  intro h0
  have h0 := ι.symm.injective (h0.trans (map_zero ι.symm).symm)
  have a : sF ι M ω 0 = 0 := congrArg Prod.fst h0
  have b : sF ι M ω 1 = 0 := congrArg Prod.snd h0
  exact sF_ne ι M ω (i := 0) (j := 1) (by decide) (a.trans b.symm)

/-- **Theorem 1 for HCTR++ with the concrete key recovery**: the statement of
`thm1_hctrpp_concrete_rec`, with the recovered keys given as `h₁ = ι⁻¹(s₀, s₁)` and
`h₂ = ι⁻¹(s₂, s₃)` in terms of the derived subkeys. -/
theorem thm1_hctrpp_concrete_hash (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    (((((Finset.univ.filter fun ω : Omega K => 2 / (2 : ℝ) ^ 64 < epsF ι M ω).card : ℕ) : ℝ)
        / Fintype.card (Omega K) ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900)) ∧
    (∀ ω : Omega K,
      (∃ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0) ∧
      (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
        ι.symm (sF ι M ω 0, sF ι M ω 1) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ)) ∧
      (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
        ι.symm (sF ι M ω 2, sF ι M ω 3) = ι.symm (s.1, 0) / (ι.symm (s.2 0) * M.ξ))) := by
  have H := thm1_hctrpp_concrete_rec ι M hM hcard
  refine ⟨H.2.2.1, fun ω => ?_⟩
  obtain ⟨e, _⟩ := (H.2.2.2.2.2 ω)
  exact ⟨e, (recover_hash_keys ι M hM ω).1, (recover_hash_keys ι M hM ω).2⟩

end PP

section Circuit
noncomputable section
open Classical
variable {D : ℕ} {β : Type*} [Fintype β] [DecidableEq β] [AddCommGroup β]

/-- Real state vectors of the register pair (input register `(ZMod 2)^D`, output register `β`). -/
abbrev State (D : ℕ) (β : Type*) := Vec D × β → ℝ

/-- The normalisation `2^{-D/2}` of the Hadamard transform on `D` qubits. -/
def hadNorm (D : ℕ) : ℝ := ((Real.sqrt 2) ^ D)⁻¹

lemma hadNorm_sq (D : ℕ) : hadNorm D * hadNorm D = ((2 : ℝ) ^ D)⁻¹ := by
  unfold hadNorm
  rw [← mul_inv, ← mul_pow, Real.mul_self_sqrt (by norm_num)]

/-- The initial state `|0⟩|0⟩`. -/
def init : State D β := fun p => if p = 0 then 1 else 0

/-- The Hadamard transform on the input register: `(H ψ)(y, z) = 2^{-D/2} Σ_x (-1)^{x·y} ψ(x, z)`. -/
def hadIn (ψ : State D β) : State D β := fun p => hadNorm D * ∑ x : Vec D, chi x p.1 * ψ (x, p.2)

/-- The oracle `|x⟩|z⟩ ↦ |x⟩|z + f x⟩` as a permutation of basis states. -/
def oracle (f : Vec D → β) (ψ : State D β) : State D β := fun p => ψ (p.1, p.2 - f p.1)

/-- The probability of measuring the input register in `y`. -/
def probOut (ψ : State D β) (y : Vec D) : ℝ := ∑ z : β, ψ (y, z) ^ 2

/-- The state of Simon's circuit before measurement: Hadamard, oracle, Hadamard on `|0⟩|0⟩`. -/
def simonState (f : Vec D → β) : State D β := hadIn (oracle f (hadIn init))

lemma hadIn_init (p : Vec D × β) : hadIn init p = hadNorm D * (if p.2 = 0 then 1 else 0) := by
  unfold hadIn init
  congr 1
  rw [Finset.sum_eq_single (0 : Vec D)]
  · simp [chi]
  · intro x _ hx
    simp [Prod.ext_iff, hx]
  · simp

lemma oracle_hadIn_init (f : Vec D → β) (p : Vec D × β) :
    oracle f (hadIn init) p = hadNorm D * (if p.2 = f p.1 then 1 else 0) := by
  unfold oracle
  rw [hadIn_init]
  simp [sub_eq_zero]

lemma simonState_apply (f : Vec D → β) (y : Vec D) (z : β) :
    simonState f (y, z) = ((2 : ℝ) ^ D)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => f x = z), chi x y := by
  have h0 : simonState f (y, z) =
      hadNorm D * ∑ x : Vec D, chi x y * oracle f (hadIn init) (x, z) := rfl
  rw [h0]
  simp only [oracle_hadIn_init]
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← hadNorm_sq]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : f x = z
  · simp [h]; ring
  · simp [h, Ne.symm h]

/-- **The output distribution of Simon's circuit** from the state vector: the probability of
measuring `y` after Hadamard, oracle and Hadamard on `|0⟩|0⟩` is the quantity `simonProb f y`. -/
theorem probOut_simonState (f : Vec D → β) (y : Vec D) :
    probOut (simonState f) y = simonProb f y := by
  unfold probOut simonProb
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [simonState_apply]

/-- The formula `P(y) = 2^{-D} Σ_t p(t) (-1)^{t·y}` for the measured distribution. -/
theorem probOut_eq (f : Vec D → β) (y : Vec D) :
    probOut (simonState f) y = ((2 : ℝ) ^ D)⁻¹ * ∑ t : Vec D, pcoll f t * chi t y := by
  rw [probOut_simonState, simonProb_eq]

/-- Without the oracle step the circuit measures `y = 0` with certainty. -/
theorem probOut_no_oracle (y : Vec D) :
    probOut (hadIn (hadIn (init : State D β))) y = probOut (simonState (fun _ => (0 : β))) y := by
  have : oracle (fun _ => (0 : β)) (hadIn (init : State D β)) = hadIn init := by
    funext p; simp [oracle]
  simp [simonState, this]

/-- Non-vacuity: for `D = 1`, `β = ZMod 2` and `f = id` the distribution is `1/2` at each `y`, and it
differs from the distribution of the circuit without oracle for the constant function. -/
theorem simonState_example :
    probOut (simonState (D := 1) (fun x : Vec 1 => x 0)) 1 = 1 / 2 ∧
    probOut (simonState (D := 1) (fun _ : Vec 1 => (0 : ZMod 2))) 1 = 0 := by
  rw [probOut_simonState, probOut_simonState]
  unfold simonProb
  have hsum : ∀ g : Vec 1 → ℝ, ∑ x : Vec 1, g x = g 0 + g (fun _ => 1) := by
    intro g
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm (fun a : ZMod 2 => g (fun _ => a)) g
      (fun a => rfl)]
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, Finset.sum_pair (by decide)]
    rfl
  have c0 : chi (0 : Vec 1) 1 = 1 := by simp [chi]
  have c1 : chi ((fun _ => 1 : Vec 1)) 1 = -1 := by
    simp [chi, dotProduct]
  have hz : ∀ v : ZMod 2, v = 0 ∨ v = 1 := zmod2_cases
  have hv : ∀ g : ZMod 2 → ℝ, ∑ v : ZMod 2, g v = g 0 + g 1 := by
    intro g
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, Finset.sum_pair (by decide)]
  constructor
  · rw [hv]
    simp only [Finset.sum_filter, hsum, c0, c1]
    simp
    norm_num
  · rw [hv]
    simp only [Finset.sum_filter, hsum, c0, c1]
    simp

end
end Circuit


end HctrH
