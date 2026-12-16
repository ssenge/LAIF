import Mathlib
/-! Rational LDL factorization of a positive definite symmetric rational matrix:
`G = Uᵀ D U` with `U` upper unitriangular and `D` diagonal with positive entries. -/
open Matrix Finset
namespace U12L25

/-- Positive definite symmetric rational matrix. -/
def RatPosDef {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  Gᵀ = G ∧ ∀ x : Fin n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)

lemma UDU_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (i j : Fin n) :
    (Uᵀ * diagonal d * U) i j = ∑ k, U k i * d k * U k j := by
  simp [Matrix.mul_apply, diagonal_apply, Matrix.mul_diagonal, Matrix.transpose_apply]

lemma quad_expand {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (hs : Gᵀ = G) (t : ℚ) (x : Fin n → ℚ) :
    (Fin.cons t x : Fin (n+1) → ℚ) ⬝ᵥ (G *ᵥ (Fin.cons t x)) =
      G 0 0 * t ^ 2 + 2 * t * (∑ j, G 0 j.succ * x j) + ∑ i, ∑ j, x i * G i.succ j.succ * x j := by
  have hsym : ∀ i j, G i j = G j i := fun i j => by
    have := congrFun (congrFun hs j) i; simpa using this
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have : ∑ i, x i * (G i.succ 0 * t) = t * ∑ j, G 0 j.succ * x j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hsym i.succ 0]; ring
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ i, ∑ j, x i * (G i.succ j.succ * x j) = ∑ i, ∑ j, x i * G i.succ j.succ * x j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  have h3 : ∑ i, x i * (G i.succ 0 * t) = t * ∑ j, G 0 j.succ * x j := this
  have h4 : ∑ x_1, t * (G 0 x_1.succ * x x_1) = t * ∑ j, G 0 j.succ * x j := by rw [Finset.mul_sum]
  rw [h3, h4]

  rw [← Finset.mul_sum (s := Finset.univ) (a := 2 * t)]
  ring


/-- Existence of the rational LDL factorization. -/
theorem ldl_exists : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℚ), RatPosDef G →
    ∃ (U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ), U.BlockTriangular id ∧ (∀ i, U i i = 1) ∧
      (∀ i, 0 < d i) ∧ G = Uᵀ * diagonal d * U := by
  intro n
  induction n with
  | zero =>
    intro G _
    exact ⟨G, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro G ⟨hs, hp⟩
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := congrFun (congrFun hs j) i; simpa using this
    set a : ℚ := G 0 0 with ha_def
    have ha : 0 < a := by
      have := hp (Fin.cons 1 (fun _ => 0)) (by
        intro h; have := congrFun h 0; simp at this)
      have h2 := quad_expand G hs 1 (fun _ => 0)
      simpa [h2] using this
    set b : Fin n → ℚ := fun j => G 0 j.succ with hb_def
    set G' : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => G i.succ j.succ - b i * b j / a with hG'
    have hG'a : ∀ i j, G' i j = G i.succ j.succ - b i * b j / a := fun i j => rfl
    have hG's : G'ᵀ = G' := by
      ext i j; rw [transpose_apply, hG'a, hG'a, hsym j.succ i.succ]; ring
    have hG'p : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (G' *ᵥ x) := by
      intro x hx
      have hne : (Fin.cons (-(∑ j, b j * x j) / a) x : Fin (n+1) → ℚ) ≠ 0 := by
        intro h; apply hx; ext j; have := congrFun h j.succ; simpa using this
      have h1 := hp _ hne
      rw [quad_expand G hs, ← ha_def] at h1
      have key : x ⬝ᵥ (G' *ᵥ x) = ∑ i, ∑ j, x i * G i.succ j.succ * x j - (∑ j, b j * x j) ^ 2 / a := by
        have e : ∀ i, (G' *ᵥ x) i = ∑ j, G i.succ j.succ * x j - b i * (∑ j, b j * x j) / a := by
          intro i
          simp only [mulVec, dotProduct, hG'a, sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp only [dotProduct, e, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        · rw [sq]
          have : ((∑ j, b j * x j) * ∑ j, b j * x j) / a = ∑ i, x i * ((b i * ∑ j, b j * x j) / a) := by
            rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => by ring)
          exact this.symm
      rw [key]
      have : a * (-(∑ j, b j * x j) / a) ^ 2 + 2 * (-(∑ j, b j * x j) / a) * (∑ j, G 0 j.succ * x j)
          = -(∑ j, b j * x j) ^ 2 / a := by
        have : (∑ j, G 0 j.succ * x j) = ∑ j, b j * x j := rfl
        rw [this]; field_simp; ring
      rw [this] at h1
      calc (0:ℚ) < _ := h1
        _ = _ := by ring
    obtain ⟨U', d', hU', hU'1, hd', hG'eq⟩ := ih G' ⟨hG's, hG'p⟩
    let U : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun j' => b j' / a) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hU0 : ∀ j' : Fin n, U 0 j'.succ = b j' / a := fun j' => rfl
    have hU00 : U 0 0 = 1 := rfl
    have hUs0 : ∀ i' : Fin n, U i'.succ 0 = 0 := fun i' => rfl
    have hUss : ∀ i' j' : Fin n, U i'.succ j'.succ = U' i' j' := fun i' j' => rfl
    refine ⟨U, Fin.cons a d', ?_, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ i' =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j' => rw [hUss]; exact hU' (by simpa using hij)
    · intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ i' => rw [hUss]; exact hU'1 i'
    · intro i
      induction i using Fin.cases with
      | zero => exact ha
      | succ i' => simpa using hd' i'
    · ext i j
      rw [UDU_apply, Fin.sum_univ_succ]
      have hGe : ∀ i' j' : Fin n, (∑ k, U' k i' * d' k * U' k j') = G' i' j' := by
        intro i' j'; rw [← UDU_apply, ← hG'eq]
      have hane : a ≠ 0 := ha.ne'
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [hU00, hUs0]; rfl
        | succ j' => simp [hU00, hUs0, hU0]; field_simp; rfl
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp [hUs0, hU0, hU00]; rw [hsym i'.succ 0]; field_simp; rfl
        | succ j' =>
          simp only [hUss, hU0, Fin.cons_zero, Fin.cons_succ]
          rw [hGe, hG'a]; field_simp; ring
