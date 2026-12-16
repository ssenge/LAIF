import Mathlib

/-!
# Counting invertible matrices over finite commutative rings

The proportion of invertible matrices in `M_d(S)` for a finite commutative ring `S` equals that over
`S / N` for an ideal `N` of nilpotent elements, and over a finite product of finite fields it is the
product of the proportions over the factors.
-/

open Matrix

namespace U12L13

/-- The number of invertible `d × d` matrices over `S`. -/
noncomputable def nInv (d : ℕ) (S : Type*) [CommRing S] : ℕ :=
  Nat.card {A : Matrix (Fin d) (Fin d) S // IsUnit A}

/-- Counting a preimage under a surjective additive homomorphism of finite groups. -/
theorem card_preimage_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (U : Set H) :
    Nat.card (φ ⁻¹' U) * Nat.card H = Nat.card U * Nat.card G := by
  classical
  let s : H → G := Function.surjInv hφ
  have hs : ∀ y, φ (s y) = y := Function.surjInv_eq hφ
  let e : G ≃ H × φ.ker :=
    { toFun := fun g => (φ g, ⟨g - s (φ g), by simp [AddMonoidHom.mem_ker, map_sub, hs]⟩)
      invFun := fun p => s p.1 + p.2.1
      left_inv := fun g => by simp
      right_inv := fun p => by
        obtain ⟨y, k, hk⟩ := p
        have hk' : φ k = 0 := hk
        simp [map_add, hs, hk'] }
  have h1 : Nat.card (φ ⁻¹' U) = Nat.card U * Nat.card φ.ker := by
    have : Nat.card (φ ⁻¹' U) = Nat.card {p : H × φ.ker // p.1 ∈ U} :=
      Nat.card_congr (e.subtypeEquiv (fun g => by simp [e]))
    rw [this]
    let e2 : {p : H × φ.ker // p.1 ∈ U} ≃ U × φ.ker :=
      { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    rw [Nat.card_congr e2, Nat.card_prod]
  have h2 : Nat.card G = Nat.card H * Nat.card φ.ker := by
    rw [Nat.card_congr e, Nat.card_prod]
  rw [h1, h2]; ring

theorem card_matrix (d : ℕ) (S : Type*) [Finite S] :
    Nat.card (Matrix (Fin d) (Fin d) S) = Nat.card S ^ (d * d) := by
  have : Nat.card (Matrix (Fin d) (Fin d) S) = Nat.card (Fin d × Fin d → S) :=
    Nat.card_congr (Equiv.refl _) |>.trans (Nat.card_congr (Equiv.curry (Fin d) (Fin d) S).symm) |> fun h => by
      exact h
  rw [this, Nat.card_fun]; simp [Nat.card_eq_fintype_card, pow_mul]

theorem isUnit_of_map_unit {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')
    (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x) {x : S}
    (hx : IsUnit (f x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := hf (↑u⁻¹ : S')
  have h1 : f (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, ← hu]; simp
  have hn := hnil _ h1
  have : IsUnit (x * y) := by
    simpa using hn.isUnit_add_one
  exact isUnit_of_mul_isUnit_left this

theorem isUnit_matrix_map_iff {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')
    (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) S) : IsUnit (A.map f) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have : (A.map f).det = f A.det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  exact ⟨isUnit_of_map_unit f hf hnil, fun h => h.map f⟩

/-- The proportion of invertible matrices is unchanged modulo nilpotents. -/
theorem nInv_mul_card (d : ℕ) {S S' : Type*} [CommRing S] [CommRing S'] [Finite S] [Finite S']
    (f : S →+* S') (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x) :
    nInv d S * Nat.card S' ^ (d * d) = nInv d S' * Nat.card S ^ (d * d) := by
  classical
  let φ : Matrix (Fin d) (Fin d) S →+ Matrix (Fin d) (Fin d) S' := (f.mapMatrix : _ →+* _).toAddMonoidHom
  have hφ : Function.Surjective φ := by
    intro B
    refine ⟨B.map (Function.surjInv hf), ?_⟩
    ext i j
    simp [φ, Function.surjInv_eq hf]
  have h := card_preimage_surj φ hφ {B | IsUnit B}
  have hset : (φ ⁻¹' {B | IsUnit B}) = {A | IsUnit A} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    exact isUnit_matrix_map_iff f hf hnil A
  rw [hset] at h
  unfold nInv
  rw [card_matrix, card_matrix] at h
  exact_mod_cast h

/-- Matrices over a finite product of rings are tuples of matrices. -/
def matPiEquiv (d : ℕ) {ι : Type*} (F : ι → Type*) [∀ i, CommRing (F i)] :
    Matrix (Fin d) (Fin d) (∀ i, F i) ≃ ∀ i, Matrix (Fin d) (Fin d) (F i) where
  toFun A i := A.map (fun x => x i)
  invFun M := Matrix.of fun a b i => M i a b
  left_inv A := by ext a b i; rfl
  right_inv M := by ext i a b; rfl

theorem isUnit_pi_iff (d : ℕ) {ι : Type*} (F : ι → Type*) [∀ i, CommRing (F i)]
    (A : Matrix (Fin d) (Fin d) (∀ i, F i)) :
    IsUnit A ↔ ∀ i, IsUnit (matPiEquiv d F A i) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have : ∀ i, (matPiEquiv d F A i).det = A.det i := by
    intro i
    exact (RingHom.map_det (Pi.evalRingHom F i) A).symm
  simp_rw [Matrix.isUnit_iff_isUnit_det, this]
  exact Pi.isUnit_iff

theorem nInv_pi (d : ℕ) {ι : Type*} [Fintype ι] (F : ι → Type*) [∀ i, CommRing (F i)]
    [∀ i, Finite (F i)] : nInv d (∀ i, F i) = ∏ i, nInv d (F i) := by
  unfold nInv
  have e1 : {A : Matrix (Fin d) (Fin d) (∀ i, F i) // IsUnit A} ≃
      {M : ∀ i, Matrix (Fin d) (Fin d) (F i) // ∀ i, IsUnit (M i)} :=
    (matPiEquiv d F).subtypeEquiv (fun A => isUnit_pi_iff d F A)
  rw [Nat.card_congr (e1.trans (Equiv.subtypePiEquivPi)), Nat.card_pi]

theorem nInv_field (d : ℕ) (F : Type*) [Field F] [Fintype F] :
    nInv d F = ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ (i : ℕ)) := by
  unfold nInv
  have e : {A : Matrix (Fin d) (Fin d) F // IsUnit A} ≃ Matrix.GeneralLinearGroup (Fin d) F :=
    (Equiv.ofBijective (fun u : (Matrix (Fin d) (Fin d) F)ˣ => (⟨u.1, u.isUnit⟩ : {A // IsUnit A}))
      ⟨fun u v h => Units.ext (congrArg Subtype.val h), fun A => by
        obtain ⟨A, hA⟩ := A
        obtain ⟨u, rfl⟩ := hA
        exact ⟨u, rfl⟩⟩).symm
  rw [Nat.card_congr e]
  exact Matrix.card_GL_field d

/-- The proportion of invertible matrices over a finite field with `q` elements. -/
theorem nInv_field_ratio (d : ℕ) (F : Type*) [Field F] [Fintype F] :
    (nInv d F : ℝ) / (Fintype.card F : ℝ) ^ (d * d) =
      ∏ l ∈ Finset.Icc 1 d, (1 - 1 / (Fintype.card F : ℝ) ^ l) := by
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq1 : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [nInv_field]
  set q : ℕ := Fintype.card F with hqdef
  have hqR : (0:ℝ) < q := hq
  have h1 : ((∏ i : Fin d, (q ^ d - q ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i : Fin d, ((q:ℝ) ^ d - (q:ℝ) ^ (i : ℕ)) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega))]
    push_cast; rfl
  rw [h1]
  have h2 : (q:ℝ) ^ (d * d) = ∏ _i : Fin d, (q:ℝ) ^ d := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [h2, ← Finset.prod_div_distrib]
  have h3 : ∀ i : Fin d, ((q:ℝ) ^ d - (q:ℝ) ^ (i : ℕ)) / (q:ℝ) ^ d = 1 - 1 / (q:ℝ) ^ (d - (i : ℕ)) := by
    intro i
    have hi : (i : ℕ) ≤ d := i.2.le
    have : (q:ℝ) ^ d = (q:ℝ) ^ (i : ℕ) * (q:ℝ) ^ (d - (i : ℕ)) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp
  rw [Finset.prod_congr rfl (fun i _ => h3 i), Fin.prod_univ_eq_prod_range (fun i => 1 - 1 / (q:ℝ) ^ (d - i)) d]
  refine Finset.prod_nbij' (fun i => d - i) (fun l => d - l) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; omega
  · intro l hl; simp at hl ⊢; omega
  · intro i hi; simp at hi; omega
  · intro l hl; simp at hl; omega
  · intro i _; rfl

end U12L13
