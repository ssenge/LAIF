import Mathlib
import MultiFactorSBContent
import U04Q_Lattice
import U04Q_Cost

namespace U04Q

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- Unconditional short basis for small moduli: for all `d ≥ 1`, `r : ℕ`, `N` with `NeZero N` and
`N < e^{10 d}`, and every `b : Fin d → ℕ`, `x : Fin r → (ZMod N)ˣ`, the relation lattice
`InRel N d r b x` has a generating set of `d + r` vectors of Euclidean norm at most
`e^{42 (d + r)}`. -/
theorem shortBasis_small_modulus (d r : ℕ) (hd : 1 ≤ d) (N : ℕ) [NeZero N]
    (hN : (N : ℝ) < Real.exp (10 * (d : ℝ))) (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ) :
    HasShortBasis (d + r) (InRel N d r b x) (Real.exp (42 * ((d : ℝ) + r))) := by
  have _ : 1 ≤ d := hd
  let M : ℕ := N.totient
  have hM1 : 1 ≤ M := Nat.totient_pos.mpr (NeZero.pos N)
  have hMleN : M ≤ N := Nat.totient_le N
  have hL : ∀ v : Fin (d + r) → ℤ, (M : ℤ) • v ∈ relLat (cU b x) :=
    smul_totient_mem_relLat (cU b x)
  obtain ⟨g, hgL, hgB, hgGen⟩ := exists_short_basis_of_contains (d + r) M hM1 (relLat (cU b x)) hL
  refine ⟨g, fun i => (inRel_iff_relLat b x (g i)).mpr (hgL i), ?_,
    fun v hv => hgGen v ((inRel_iff_relLat b x v).mp hv)⟩
  intro i
  have hnorm_le : Real.sqrt (∑ j : Fin (d + r), ((g i j : ℤ) : ℝ) ^ 2) ≤
      (M : ℝ) * Real.sqrt ((d : ℝ) + (r : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq_term : ∀ j : Fin (d + r), ((g i j : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      intro j
      have habs : |((g i j : ℤ) : ℝ)| ≤ (M : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hgB i j
      have hbounds := abs_le.mp habs
      nlinarith
    calc ∑ j : Fin (d + r), ((g i j : ℤ) : ℝ) ^ 2
        ≤ ∑ _j : Fin (d + r), (M : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hsq_term j
      _ = ((d + r : ℕ) : ℝ) * (M : ℝ) ^ 2 := by simp
      _ = ((d : ℝ) + (r : ℝ)) * (M : ℝ) ^ 2 := by push_cast; ring
      _ = ((M : ℝ) * Real.sqrt ((d : ℝ) + (r : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hMR : (M : ℝ) ≤ Real.exp (10 * (d : ℝ)) :=
    (by exact_mod_cast hMleN : (M : ℝ) ≤ (N : ℝ)).trans hN.le
  calc Real.sqrt (∑ j : Fin (d + r), ((g i j : ℤ) : ℝ) ^ 2)
      ≤ (M : ℝ) * Real.sqrt ((d : ℝ) + (r : ℝ)) := hnorm_le
    _ ≤ Real.exp (10 * (d : ℝ)) * Real.sqrt ((d : ℝ) + (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hMR (Real.sqrt_nonneg _)
    _ ≤ Real.exp (42 * ((d : ℝ) + (r : ℝ))) := exp_sqrt_le_exp d r

/-- Range check against `no_short_basis`: for `d ≥ 45`, every modulus `N` witnessing the absence
of a short basis of norm at most `e^{42 (d + 1)}` for `InRel N d 1 (fun _ => 1) x` satisfies
`e^{10 d} ≤ N`. -/
theorem no_short_basis_range (d : ℕ) (hd : 45 ≤ d) (N : ℕ) [NeZero N]
    (x : Fin 1 → (ZMod N)ˣ)
    (hno : ¬ HasShortBasis (d + 1) (InRel N d 1 (fun _ => 1) x)
      (Real.exp (42 * ((d : ℝ) + (1 : ℕ))))) :
    Real.exp (10 * (d : ℝ)) ≤ (N : ℝ) := by
  by_contra hlt
  exact hno (shortBasis_small_modulus d 1 (by omega) N (lt_of_not_ge hlt) (fun _ => 1) x)

/-- Non-trivial modulus `N = 7` with `d = 2`, `r = 1`, `b = (3, 5)`, and `x = (3)`: all
hypotheses of `ShortBasisFromMoments` hold (every Dirichlet character modulo `7` has order
dividing `6 < e^{20}`, so the sum over large-order characters is empty) and the filtered set has
full cardinality by `shortBasis_small_modulus`. -/
theorem shortBasis_instance_7 :
    let b0 : Fin 2 → ℕ := ![3, 5]
    let S : Finset (Fin 2 → ℕ) := {b0}
    let x : Fin 1 → (ZMod 7)ˣ := fun _ => unitOf 7 3
    (2 ≤ 2 ∧ 1 ≤ 2 ∧ ((7 : ℕ) : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod 7)) ∧
      (∀ H : ℕ, Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ H →
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 7 =>
            Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (avgR S (fun b => ‖Fchar χ H 2 b‖ ^ 2)) ≤
            ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * (H : ℝ) ^ 2)) ∧
    (S.filter (fun b => HasShortBasis (2 + 1) (InRel 7 2 1 b x)
        (Real.exp (42 * (((2 : ℕ) : ℝ) + (1 : ℕ)))))).card = S.card := by
  intro b0 S x
  have h7lt : ((7 : ℕ) : ℝ) < Real.exp (10 * ((2 : ℕ) : ℝ)) := by
    have h1 := Real.add_one_le_exp (10 * ((2 : ℕ) : ℝ))
    norm_num at h1 ⊢
    linarith
  refine ⟨⟨le_rfl, by omega, ?_, ⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, ?_⟩
  · have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have h4 : Real.exp (((2 : ℕ) : ℝ) ^ 2) = Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [h4]
    norm_num
    nlinarith
  · intro b hb i
    rw [Finset.mem_singleton] at hb
    subst hb
    fin_cases i
    · change IsUnit ((3 : ℕ) : ZMod 7)
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr (by omega))
    · change IsUnit ((5 : ℕ) : ZMod 7)
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr (by omega))
  · intro H _
    have hempty : Finset.univ.filter (fun χ : DirichletCharacter ℂ 7 =>
        Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun χ _ => ?_
      intro hle
      have hdvd : orderOf χ ∣ 6 := dirichlet_orderOf_dvd_six χ
      have hle6 : orderOf χ ≤ 6 := Nat.le_of_dvd (by omega) hdvd
      have hle6R : (orderOf χ : ℝ) ≤ 6 := by exact_mod_cast hle6
      have h1 := Real.add_one_le_exp (10 * ((2 : ℕ) : ℝ))
      norm_num at h1 hle
      linarith
    rw [hempty, Finset.sum_empty]
    positivity
  · rw [Finset.filter_true_of_mem]
    intro b _
    exact shortBasis_small_modulus 2 1 (by omega) 7 h7lt b x

/-- The range `N < e^{10 d}` of `shortBasis_small_modulus` cannot be extended to `N ≤ e^{d²}`
without the moment hypothesis: for every `d ≥ 45` there exist `N` with `e^{10 d} ≤ N ≤ e^{d²}`
and `x : Fin 1 → (ZMod N)ˣ` such that `InRel N d 1 (fun _ => 1) x` has no short basis of norm
at most `e^{42 (d + 1)}`. -/
theorem shortBasis_needs_range (d : ℕ) (hd : 45 ≤ d) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin 1 → (ZMod N)ˣ),
      Real.exp (10 * (d : ℝ)) ≤ (N : ℝ) ∧ (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧
      ¬ HasShortBasis (d + 1) (InRel N d 1 (fun _ => 1) x)
        (Real.exp (42 * ((d : ℝ) + (1 : ℕ)))) := by
  obtain ⟨N, hN, x, hNle, hno⟩ := MultiFactor.no_short_basis d hd
  exact ⟨N, hN, x, @no_short_basis_range d hd N hN x hno, hNle, hno⟩

/-- Cost of Theorem 1 under the range `m ≥ 2` of [1, Lemma 4.1]: with `d = ⌈√n⌉` and numbers of
`m` bits (`2 ≤ m ≤ 31 d`), the circuit has `O(n^{3/2} log² n)` gates and `O(n log² n)` qubits. -/
theorem cost_theorem2 (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ) (hT : ProductCostBound2 T)
    (hC : CircuitCostBound T G Q) :
    ∃ C : ℝ, ∀ n d m : ℕ, 4 ≤ n → d = ⌈Real.sqrt n⌉₊ → 2 ≤ m → m ≤ 31 * d →
      G n d m ≤ C * (Real.sqrt n * n) * (Real.log n) ^ 2 ∧
      Q n d m ≤ C * n * (Real.log n) ^ 2 := by
  obtain ⟨c1, hc1, hT'⟩ := hT
  obtain ⟨c, hc, hC'⟩ := hC
  refine ⟨3 / 2 * c * (1 + 2000 * c1), fun n d m hn hd hm2 hm => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hn4
  have hdlt : (d : ℝ) < Real.sqrt n + 1 := by rw [hd]; exact Nat.ceil_lt_add_one (by positivity)
  have hdge : Real.sqrt n ≤ d := by rw [hd]; exact Nat.le_ceil _
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := le_trans hx hdge
    exact_mod_cast this
  have hd15 : (d : ℝ) ≤ 3 / 2 * Real.sqrt n := by linarith
  obtain ⟨hT0, hTle⟩ := hT' m d hm2 hd2
  have hca := cost_arithmetic n hn d hd m hm
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hTn : T m d ≤ 2000 * c1 * (n * (Real.log n) ^ 2) := by
    calc T m d ≤ c1 * (((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d)) := by
          have := hTle; linarith
      _ ≤ c1 * (2000 * n * (Real.log n) ^ 2) := mul_le_mul_of_nonneg_left hca hc1
      _ = 2000 * c1 * (n * (Real.log n) ^ 2) := by ring
  have hnl : (n : ℝ) * Real.log n ≤ n * (Real.log n) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg this (sub_nonneg.mpr hlogn), Real.log_pos (by linarith : (1 : ℝ) < n)]
  have hsum : (n : ℝ) * Real.log n + T m d ≤ (1 + 2000 * c1) * (n * (Real.log n) ^ 2) := by
    nlinarith
  have hsum0 : 0 ≤ (n : ℝ) * Real.log n + T m d := by
    have : (0 : ℝ) ≤ n * Real.log n := by positivity
    linarith
  obtain ⟨hG, hQ⟩ := hC' n d m hd2
  constructor
  · calc G n d m ≤ c * d * (n * Real.log n + T m d) := hG
      _ ≤ c * (3 / 2 * Real.sqrt n) * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hd15 hc) hsum hsum0 (by positivity)
      _ = 3 / 2 * c * (1 + 2000 * c1) * (Real.sqrt n * n) * (Real.log n) ^ 2 := by ring
  · calc Q n d m ≤ c * (n * Real.log n + T m d) := hQ
      _ ≤ c * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hc
      _ ≤ 3 / 2 * c * (1 + 2000 * c1) * n * (Real.log n) ^ 2 := by
          have : 0 ≤ c * ((1 + 2000 * c1) * (n * (Real.log n) ^ 2)) := by positivity
          nlinarith

/-- Non-vacuity of `cost_theorem2`: the explicit functions `T m d = m d log d log (m d)`,
`G n d m = d (n log n + T m d)`, and `Q n d m = n log n + T m d` satisfy `ProductCostBound2 T`
(with constant `1`) and `CircuitCostBound T G Q`, and the parameter range is inhabited at
`n = 4`, `d = 2`, `m = 2`. -/
theorem cost_theorem2_content :
    (∃ (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ),
      ProductCostBound2 T ∧ CircuitCostBound T G Q) ∧
    (∃ n d m : ℕ, 4 ≤ n ∧ d = ⌈Real.sqrt n⌉₊ ∧ 2 ≤ m ∧ m ≤ 31 * d) := by
  constructor
  · refine ⟨fun m d => ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d),
      fun n d m => d * (n * Real.log n + ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d)),
      fun n d m => n * Real.log n + ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d), ?_, ?_⟩
    · refine ⟨1, zero_le_one, fun m d hm hd => ⟨?_, by simp⟩⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have h1 : 0 ≤ Real.log d := Real.log_nonneg hd1
      have h2 : 0 ≤ Real.log ((m : ℝ) * d) := Real.log_nonneg (by nlinarith)
      positivity
    · refine ⟨1, zero_le_one, fun n d m _ => ⟨by simp, by simp⟩⟩
  · refine ⟨4, 2, 2, le_rfl, ?_, le_rfl, by omega⟩
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    simp

end U04Q
