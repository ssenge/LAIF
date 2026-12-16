import Mathlib
import MlweI
import U11T5_CRT
/-! The torus of Lemma 8 from the cyclotomic ring.

For a prime `q` and a conductor `c`, the torus is the additive group of the ring
`Rq = (ZMod q)[X] / (Φ_c)`.  When `Φ_c` splits over `ZMod q`, the inverse of the Chinese remainder
isomorphism embeds the slot vectors `(ZMod c)ˣ → ZMod q` as `ι`, the Galois group `(ZMod c)ˣ` acts
by the conjugates of the slot permutations, and the noise law is invariant under this action. -/
open Real MlweC MlweE MlweH MlweI Polynomial

namespace U11T5

/-- The prime used for the residue field. -/
abbrev Fq (q : ℕ) := ZMod (pr q)

/-- The slot group of conductor `c`. -/
abbrev Uc (c : ℕ) := (ZMod (max c 1))ˣ

instance (c : ℕ) : NeZero (max c 1) := ⟨by omega⟩

/-- The torus: the cyclotomic ring modulo `q`. -/
abbrev Tq (c q : ℕ) := Rq (pr q) (max c 1)

instance finiteTq (c q : ℕ) : Finite (Tq c q) := by
  have : Module.Finite (ZMod (pr q)) (Tq c q) :=
    (AdjoinRoot.powerBasis (cyclotomic_ne_zero (max c 1) (ZMod (pr q)))).finite
  exact Module.finite_of_finite (ZMod (pr q))

noncomputable instance fintypeTq (c q : ℕ) : Fintype (Tq c q) := Fintype.ofFinite _

open Classical in
/-- The slot embedding: the inverse CRT isomorphism when `Φ_c` splits, else zero. -/
noncomputable def iotaNF (c q : ℕ) : (Uc c → Fq q) →+ Tq c q :=
  if h : ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1) then
    ((crt h.choose_spec).symm : (Uc c → Fq q) ≃ₐ[Fq q] Tq c q).toLinearMap.toAddMonoidHom
  else 0

open Classical in
/-- The Galois action: the slot permutation transported by the Chinese remainder isomorphism. -/
noncomputable def sigmaNF (c q : ℕ) (t : Uc c) : Tq c q ≃+ Tq c q :=
  if h : ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1) then
    (crt h.choose_spec).toAddEquiv.trans
      ((MlweI.σEquiv (F := Fq q) (U := Uc c) t).trans (crt h.choose_spec).symm.toAddEquiv)
  else AddEquiv.refl _

lemma hσ_NF (c q : ℕ) (t : Uc c) (x : Uc c → Fq q) :
    sigmaNF c q t (iotaNF c q x) = iotaNF c q (σV t x) := by
  unfold sigmaNF iotaNF
  by_cases h : ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1)
  · simp only [dif_pos h]
    simp [MlweI.σEquiv]
    rfl
  · simp [dif_neg h]

lemma iota_bij (c q : ℕ) (h : ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1)) :
    Function.Bijective (iotaNF c q) := by
  unfold iotaNF
  rw [dif_pos h]
  exact (crt h.choose_spec).symm.bijective

/-- The noise law: mass `2/(|T|+1)` at `0` and `1/(|T|+1)` elsewhere. -/
noncomputable def nuNF (c q : ℕ) (_α : ℝ) (t : Tq c q) : ℝ :=
  (1 : ℝ) / ((Fintype.card (Tq c q) : ℝ) + 1) +
    if t = 0 then (1 : ℝ) / ((Fintype.card (Tq c q) : ℝ) + 1) else 0

lemma nuNF_pos (c q : ℕ) (α : ℝ) (t : Tq c q) : 0 < nuNF c q α t := by
  unfold nuNF
  have : (0 : ℝ) < Fintype.card (Tq c q) := Nat.cast_pos.2 Fintype.card_pos
  split_ifs <;> positivity

lemma nuNF_sum (c q : ℕ) (α : ℝ) : ∑ t, nuNF c q α t = 1 := by
  unfold nuNF
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have : (0 : ℝ) < Fintype.card (Tq c q) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma nuNF_sigma (c q : ℕ) (α : ℝ) (t : Uc c) (x : Tq c q) :
    nuNF c q α (sigmaNF c q t x) = nuNF c q α x := by
  have h : sigmaNF c q t x = 0 ↔ x = 0 := map_eq_zero_iff (sigmaNF c q t) (sigmaNF c q t).injective
  unfold nuNF
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ sigmaNF c q t x = 0 := fun h' => hx (h.1 h')
    simp [hx, this]

/-- **The algebra of Lemma 8 from the cyclotomic ring.** -/
noncomputable def algNF (c q : ℕ) : Alg8 c q where
  F := Fq q
  U := Uc c
  T := Tq c q
  fT := inferInstance
  dT := Classical.decEq _
  he := fun hc => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, max_eq_left (by omega)])⟩
  hF := fun hq => by
    rw [ZMod.card]; unfold pr; simp [hq]
  σ := sigmaNF c q
  ι := iotaNF c q
  hσ := hσ_NF c q
  ν := nuNF c q
  hν0 := fun α x => (nuNF_pos c q α x).le
  hνpos := nuNF_pos c q
  hν1 := nuNF_sum c q
  hνσ := nuNF_sigma c q

end U11T5
