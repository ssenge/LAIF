import U12R_Square

/-!
# Theorem 11(b) and (c)

Lean: cost model with named primitive costs. The canonical filtration
charge is followed by the charge for reading the answer. At conductor
four, modulus three and residue zero, the coordinates are ordered as
(g,f). The vectors (1,0) and (0,3) test the two sides of the norm bound.
-/

noncomputable section
namespace U12R.Square
open U12W U12W.Square CycE U12XT11
set_option maxHeartbeats 1000000

def gaussian : Coordinates 4 V where
  ζ := Complex.I
  exp := (![1, 3] : Fin 2 → ℕ)
  vec f g := !₂[coord 1 g, coord 1 f]

theorem eval_four (z : ℂ) (x : Z) :
    evalAt (c := 4) z x = (x 0 : ℂ) + (x 1 : ℂ) * z := by
  change (∑ i : Fin 2, (x i : ℂ) * z ^ (i : ℕ)) = _
  simp [Fin.sum_univ_two]

theorem eval_coord (x : Coeff 4) : evalAt gaussian.ζ x = coord 1 x := by
  have h (y : Z) : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I = coord 1 y := by
    simp [coord]
  exact (eval_four Complex.I x).trans (h x)

theorem eval_norm (x : Z) (j : Fin 2) :
    ‖evalAt (c := 4) (gaussian.ζ ^ gaussian.exp j) x‖ ^ 2 = ‖coord 1 x‖ ^ 2 := by
  rw [eval_four, coord_sq, Complex.sq_norm, Complex.normSq_apply]
  have hi : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  fin_cases j <;> simp [gaussian, hi, Complex.mul_re, Complex.mul_im] <;> ring

theorem weight_four (f g : Coeff 4) (i : Fin 2) :
    weight gaussian f g i = ‖gaussian.vec f g‖ ^ 2 := by
  refine Eq.trans (congrArg₂ (fun a b : ℝ => a + b) (eval_norm f i) (eval_norm g i)) ?_
  change Z at f g
  change ‖coord 1 f‖ ^ 2 + ‖coord 1 g‖ ^ 2 = ‖(!₂[coord 1 g, coord 1 f] : V)‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [add_comm]

theorem metric_four (f g : Coeff 4) :
    ‖gaussian.vec f g‖ = Real.sqrt ((∑ i, weight gaussian f g i) / (Nat.totient 4 : ℝ)) := by
  let w : Fin 2 → ℝ := weight gaussian f g
  have hw (i : Fin 2) : w i = ‖gaussian.vec f g‖ ^ 2 := weight_four f g i
  change _ = Real.sqrt ((∑ i : Fin 2, w i) / ((2 : ℕ) : ℝ))
  rw [Fin.sum_univ_two, hw, hw]
  push_cast
  rw [show ∀ x : ℝ, (x + x) / 2 = x by intro x; ring, Real.sqrt_sq (norm_nonneg _)]

theorem norm_product (f g : Coeff 4) : Nm gaussian f g = ‖gaussian.vec f g‖ ^ 4 := by
  let w : Fin 2 → ℝ := weight gaussian f g
  have hw (i : Fin 2) : w i = ‖gaussian.vec f g‖ ^ 2 := weight_four f g i
  change (∏ i : Fin 2, w i) = _
  rw [Fin.prod_univ_two, hw, hw]
  ring

theorem cyclic_four : CyclicBound gaussian square P := by
  intro i hi f g hm hn
  rw [principal_eq gaussian (by decide), nu_four, one_mul, norm_product]
  change _ ≤ (‖gaussian.vec f g‖ ^ 4) ^ (1 / (2 * ((2 : ℕ) : ℝ)))
  rw [show (1 / (2 * ((2 : ℕ) : ℝ))) = (((4 : ℕ) : ℝ)⁻¹) by norm_num,
    Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)]
  exact outside hi hm hn

theorem residue_zero (f g : Coeff 4) :
    Congruent gaussian 3 0 f g ↔ coord 1 g ∈ LinearMap.range (coord 3) := by
  change (∃ r : Coeff 4, evalAt gaussian.ζ g =
    evalAt gaussian.ζ f * evalAt (c := 4) gaussian.ζ 0 +
      ((3 : ℕ) : ℂ) * evalAt gaussian.ζ r) ↔ ∃ r : Coeff 4, coord 3 r = coord 1 g
  apply exists_congr
  intro r
  have hz : evalAt (c := 4) gaussian.ζ 0 = 0 :=
    (eval_coord 0).trans (map_zero (coord 1))
  rw [hz, mul_zero, zero_add, eval_coord, eval_coord]
  simp [coord, eq_comm]

theorem ntru_four : IsNTRU gaussian square P 3 0 := by
  refine ⟨Complex.isPrimitiveRoot_I, ?_, ?_, ?_, ?_, ?_, metric_four, ?_⟩
  · change Function.Injective (![1, 3] : Fin 2 → ℕ)
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    change Fin 2 at i
    fin_cases i <;> decide
  · intro f g f' g'
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [gaussian]
    · exact map_add (coord 1) g g'
    · exact map_add (coord 1) f f'
  · intro f g f' g' _ hf hg
    rw [eval_coord, eval_coord] at hf hg
    rw [act_eq]
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [gaussian] using hg.symm
    · simpa [gaussian] using hf.symm
  · intro x
    change x ∈ slice 1 ↔ _
    constructor
    · intro hx
      obtain ⟨f, hf⟩ := hx.2.1
      obtain ⟨r, hr⟩ := hx.1
      have hh : coord 1 ((3 : ℤ) • r) = x 0 := by
        rw [← hr, map_smul]
        simp [coord, zsmul_eq_mul] <;> ring
      refine ⟨f, (3 : ℤ) • r, (residue_zero _ _).mpr ?_, ?_⟩
      · rw [hh]
        exact hx.1
      · change (!₂[coord 1 ((3 : ℤ) • r), coord 1 f] : V) = x
        rw [hh, hf]
        apply PiLp.ext
        intro j
        fin_cases j <;> simp
    · rintro ⟨f, g, hg, rfl⟩
      exact ⟨(residue_zero f g).mp hg, ⟨f, rfl⟩, by simp⟩
  · rw [top_nd, nd_ntru (by decide : 0 < (4 : ℕ).totient) (nu_pos 4).le
      (by positivity), nu_four, one_mul, Real.sqrt_eq_rpow] <;> norm_num

def unitCoeff : Coeff 4 := (![1, 0] : Z)
def triple : Coeff 4 := (![3, 0] : Z)

theorem unit_vec : gaussian.vec unitCoeff 0 = shift := by
  change (!₂[coord 1 (0 : Z), coord 1 (![1, 0] : Z)] : V) = shift
  simp [coord, shift]

theorem triple_vec : gaussian.vec 0 triple = (!₂[(3 : ℂ), 0] : V) := by
  change (!₂[coord 1 (![3, 0] : Z), coord 1 (0 : Z)] : V) = _
  simp [coord]

/-- At c = 4, q = 3 and h = 0 the vector (1,0) satisfies both tests. -/
theorem theorem11c_nonvacuous :
    3 ≤ (4 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧ RankTwo square P 4 ∧
    N1 exampleRun ∧ N2 exampleRun ∧ E1 exampleRun ∧ E23 exampleRun ∧
    Profile square P 4 ∧ LineBound square P 4 ∧ CyclicBound gaussian square P ∧
    IsNTRU gaussian square P 3 0 ∧ Congruent gaussian 3 0 unitCoeff 0 ∧
    gaussian.vec unitCoeff 0 ≠ 0 ∧ mean gaussian unitCoeff 0 < 3 ∧
    ‖gaussian.vec unitCoeff 0‖ < nu 4 * (3 : ℝ) ^ (1 / (2 : ℝ)) ∧
    Found square P ledger (gaussian.vec unitCoeff 0) := by
  have hc : Congruent gaussian 3 0 unitCoeff 0 := by
    rw [residue_zero]
    change coord 1 (0 : Z) ∈ LinearMap.range (coord 3)
    rw [map_zero]
    exact Submodule.zero_mem _
  have hn : gaussian.vec unitCoeff 0 ≠ 0 := by rw [unit_vec]; exact shift_ne
  have hs : ‖gaussian.vec unitCoeff 0‖ < nu 4 * (3 : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [unit_vec, shift_length, nu_four, one_mul, ← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht := theorem11c gaussian square exampleRun ledger (by decide) (by decide : 2 ≤ 3)
    rank_two squareN1 unique_terms additive quotient_bound square_profile square_bound
    cyclic_four 0 unitCoeff 0 ntru_four hc hn (Or.inr (by simpa using hs))
  exact ⟨by decide, by decide, rank_two, squareN1, unique_terms, additive, quotient_bound,
    square_profile, square_bound, cyclic_four, ntru_four, hc, hn, by simpa using ht.2.1,
    hs, ht.2.2.2.1⟩

/-- At the same residue and modulus the nonzero lattice vector (0,3)
has geometric mean nine and lies outside the unique interior term. -/
theorem theorem11c_without_norm :
    RankTwo square P 4 ∧ N1 exampleRun ∧ N2 exampleRun ∧ E1 exampleRun ∧ E23 exampleRun ∧
    Profile square P 4 ∧ LineBound square P 4 ∧ CyclicBound gaussian square P ∧
    IsNTRU gaussian square P 3 0 ∧ Congruent gaussian 3 0 0 triple ∧
    gaussian.vec 0 triple ≠ 0 ∧ mean gaussian 0 triple = 9 ∧
    ¬ Found square P ledger (gaussian.vec 0 triple) := by
  have hz : (gaussian.vec 0 triple) 0 = 3 := by rw [triple_vec]; simp
  refine ⟨rank_two, squareN1, unique_terms, additive, quotient_bound,
    square_profile, square_bound, cyclic_four, ntru_four, ?_, ?_, ?_, ?_⟩
  · rw [residue_zero]
    exact ⟨![1, 0], by simp [triple, coord]⟩
  · intro he
    rw [he] at hz
    norm_num at hz
  · rw [mean, norm_product, triple_vec]
    change (‖(!₂[(3 : ℂ), 0] : V)‖ ^ (2*2 : ℕ)) ^ (1 / ((2 : ℕ) : ℝ)) = _
    rw [pow_mul]
    rw [one_div, Real.pow_rpow_inv_natCast (sq_nonneg _) (by decide : (2 : ℕ) ≠ 0),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  · intro hf
    have hm : gaussian.vec 0 triple ∈ vertical 1 := hf.2.2.2.2.2.1
    have he : (gaussian.vec 0 triple) 0 = 0 := hm.2
    rw [hz] at he
    norm_num at he

end U12R.Square
