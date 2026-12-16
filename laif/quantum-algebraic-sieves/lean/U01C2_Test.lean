import Mathlib
import QuantumSieveAll

/-!
The threshold test over a finite field of characteristic two.

For polynomials `c_j` (`j ≥ 0`) over `GF(2)` in `v` variables, the test value at a point
`f : Fin (v+1) → F` (the first coordinate is `γ`, the others the assignment `x`) is
`Γ_W(x, γ) = ∑_l T(g^l) ∑_{j ≤ W} (γ g^{-l})^j` where `T(y) = ∑_j c_j(x) y^j`.
It equals `∑_{j ≤ W} c_j(x) γ^j`, so it vanishes identically when all `c_j`, `j ≤ W`, vanish and is
nonzero on at least half of the points when some `c_j` is nonzero, the degrees are at most `n` and
`2 (n + W) ≤ |F|`.
-/

open Finset MvPolynomial

namespace U01C2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Evaluation of a polynomial over `GF(2)` in `F`. -/
noncomputable def evF {v : ℕ} (p : MvPolynomial (Fin v) (ZMod 2)) (x : Fin v → F) : F :=
  MvPolynomial.eval₂ (ZMod.castHom (dvd_refl 2) F) x p

/-- The test value. -/
noncomputable def gammaW {v : ℕ} (g : Fˣ) (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (D W : ℕ)
    (f : Fin (v + 1) → F) : F :=
  ∑ l ∈ range (Fintype.card F - 1),
    (∑ j ∈ range (D + 1), evF (c j) (Fin.tail f) * ((g : F) ^ l) ^ j) *
      (∑ j ∈ range (W + 1), (f 0 * ((g : F) ^ l)⁻¹) ^ j)

/-- The threshold identity. -/
theorem gammaW_eq {v : ℕ} (g : Fˣ) (hg : orderOf g = Fintype.card F - 1)
    (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (D W : ℕ) (hD : D < Fintype.card F - 1)
    (hW : W < Fintype.card F - 1) (hc : ∀ j, D < j → c j = 0) (f : Fin (v + 1) → F) :
    gammaW g c D W f = ∑ j ∈ range (W + 1), evF (c j) (Fin.tail f) * f 0 ^ j := by
  unfold gammaW
  exact QuantumSieveAll.tsp_test_identity (ringChar.eq F 2) g hg (fun j => evF (c j) (Fin.tail f))
    D W hD hW (fun j hj => by simp [evF, hc j hj]) (f 0)

/-- No false positives. -/
theorem gammaW_zero {v : ℕ} (g : Fˣ) (hg : orderOf g = Fintype.card F - 1)
    (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (D W : ℕ) (hD : D < Fintype.card F - 1)
    (hW : W < Fintype.card F - 1) (hc : ∀ j, D < j → c j = 0) (h0 : ∀ j ≤ W, c j = 0)
    (f : Fin (v + 1) → F) : gammaW g c D W f = 0 := by
  rw [gammaW_eq g hg c D W hD hW hc]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [h0 j (by simpa [Nat.lt_succ_iff] using hj)]
  simp [evF]

/-- The polynomial in `v + 1` variables whose value is the threshold sum. -/
noncomputable def Qpoly {v : ℕ} (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (W : ℕ) :
    MvPolynomial (Fin (v + 1)) (ZMod 2) :=
  ∑ j ∈ range (W + 1), X 0 ^ j * rename Fin.succ (c j)

theorem Qpoly_eval {v : ℕ} (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (W : ℕ) (f : Fin (v + 1) → F) :
    eval₂ (ZMod.castHom (dvd_refl 2) F) f (Qpoly c W) =
      ∑ j ∈ range (W + 1), evF (c j) (Fin.tail f) * f 0 ^ j := by
  unfold Qpoly
  have hs := map_sum (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) F) f)
    (fun j => X 0 ^ j * rename Fin.succ (c j)) (range (W + 1))
  simp only [coe_eval₂Hom] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename]
  unfold evF
  simp only [Function.comp_def, Fin.tail]
  rw [mul_comm]; rfl

theorem Qpoly_degree {v n : ℕ} (c : ℕ → MvPolynomial (Fin v) (ZMod 2))
    (hdeg : ∀ j, (c j).totalDegree ≤ n) (W : ℕ) : (Qpoly c W).totalDegree ≤ n + W := by
  unfold Qpoly
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j hj
  have hj' : j ≤ W := by simpa [Nat.lt_succ_iff] using hj
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (X (0 : Fin (v + 1)) ^ j : MvPolynomial (Fin (v + 1)) (ZMod 2)).totalDegree ≤ j := by
    refine (totalDegree_pow _ _).trans ?_
    simp
  have h2 := (totalDegree_rename_le Fin.succ (c j)).trans (hdeg j)
  omega

theorem evalHom_C {v : ℕ} (q : MvPolynomial (Fin v) (ZMod 2)) :
    (eval₂Hom (Polynomial.C.comp C) (fun k : Fin v => Polynomial.C (X k)) q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, hp, map_mul]; simp

theorem Qpoly_ne {v : ℕ} (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (W : ℕ)
    (h : ∃ j ≤ W, c j ≠ 0) : Qpoly c W ≠ 0 := by
  obtain ⟨j0, hj0, hc0⟩ := h
  intro hQ
  have e : finSuccEquiv (ZMod 2) v (Qpoly c W) =
      ∑ j ∈ range (W + 1), Polynomial.X ^ j * Polynomial.C (c j) := by
    unfold Qpoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, finSuccEquiv_X_zero]
    congr 1
    rw [finSuccEquiv_apply, eval₂Hom_rename]
    simp only [Function.comp_def, Fin.cases_succ]
    exact evalHom_C (c j)
  have := congrArg (fun q => (finSuccEquiv (ZMod 2) v q).coeff j0) hQ
  simp only [map_zero, Polynomial.coeff_zero, e, Polynomial.finsetSum_coeff] at this
  rw [Finset.sum_eq_single j0] at this
  · simp at this; exact hc0 this
  · intro b hb hne
    simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C, hne.symm]
  · intro hn; exact absurd (by simpa [Nat.lt_succ_iff] using hj0) hn

/-- At least half of the points give a nonzero test value. -/
theorem gammaW_count {v n : ℕ} (g : Fˣ) (hg : orderOf g = Fintype.card F - 1)
    (c : ℕ → MvPolynomial (Fin v) (ZMod 2)) (D W : ℕ) (hD : D < Fintype.card F - 1)
    (hW : W < Fintype.card F - 1) (hc : ∀ j, D < j → c j = 0)
    (hdeg : ∀ j, (c j).totalDegree ≤ n) (hex : ∃ j ≤ W, c j ≠ 0)
    (hF : 2 * (n + W) ≤ Fintype.card F) :
    2 * (Finset.univ.filter fun f : Fin (v + 1) → F => gammaW g c D W f = 0).card ≤
      Fintype.card F ^ (v + 1) := by
  set φ : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hφ : Function.Injective φ := φ.injective
  set p := MvPolynomial.map φ (Qpoly c W) with hp
  have hp0 : p ≠ 0 := by
    intro h
    exact Qpoly_ne c W hex ((MvPolynomial.map_injective φ hφ) (by rw [← hp, h, map_zero]))
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hp0 (Finset.univ : Finset F)
  have hdegp : p.totalDegree ≤ n + W := (Finset.sup_mono (MvPolynomial.support_map_subset φ (Qpoly c W))).trans (Qpoly_degree c hdeg W)
  have hzero : (Finset.univ.filter fun f : Fin (v + 1) → F => gammaW g c D W f = 0) =
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F)).filter
        (fun f => MvPolynomial.eval f p = 0) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, implies_true, and_true]
    rw [gammaW_eq g hg c D W hD hW hc, hp, MvPolynomial.eval_map, Qpoly_eval]
  rw [hzero]
  have hcard : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by
    exact_mod_cast Fintype.card_pos
  simp only [card_univ] at hSZ
  rw [div_le_div_iff₀ (by positivity) hcard] at hSZ
  have hSZ' : ((Finset.filter (fun f => MvPolynomial.eval f p = 0)
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F))).card : ℚ≥0) *
        Fintype.card F ≤ (p.totalDegree : ℚ≥0) * Fintype.card F ^ (v + 1) := hSZ
  have hN : (Finset.filter (fun f => MvPolynomial.eval f p = 0)
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F))).card *
        Fintype.card F ≤ p.totalDegree * Fintype.card F ^ (v + 1) := by exact_mod_cast hSZ'
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have h3 : (Finset.filter (fun f => MvPolynomial.eval f p = 0)
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F))).card *
        Fintype.card F * 2 ≤ Fintype.card F ^ (v + 1) * Fintype.card F := by
    calc _ ≤ p.totalDegree * Fintype.card F ^ (v + 1) * 2 := Nat.mul_le_mul_right 2 hN
      _ ≤ (n + W) * 2 * Fintype.card F ^ (v + 1) := by
          have := hdegp
          nlinarith [Nat.zero_le (Fintype.card F ^ (v + 1))]
      _ ≤ Fintype.card F * Fintype.card F ^ (v + 1) := by
          apply Nat.mul_le_mul_right; omega
      _ = _ := by ring
  have : (Finset.filter (fun f => MvPolynomial.eval f p = 0)
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F))).card * 2 ≤
        Fintype.card F ^ (v + 1) := by
    have h4 : (Finset.filter (fun f => MvPolynomial.eval f p = 0)
      (Fintype.piFinset fun _ : Fin (v + 1) => (Finset.univ : Finset F))).card * 2 *
        Fintype.card F ≤ Fintype.card F ^ (v + 1) * Fintype.card F := by
      calc _ = _ * Fintype.card F * 2 := by ring
        _ ≤ _ := h3
    exact Nat.le_of_mul_le_mul_right h4 hpos
  omega

end U01C2
