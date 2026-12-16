import Mathlib
import MultiFactorShortBasis
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-! Non-vacuity of `ShortBasisFromMoments`: an instance where the hypotheses hold and the
conclusion is true, and instances where the moment bound is dropped and the conclusion fails. -/

lemma dirichlet_one_subsingleton (χ : DirichletCharacter ℂ 1) : χ = 1 := by
  ext a
  have : a = 1 := Subsingleton.elim _ _
  subst this
  simp

/-- Trivial modulus `N = 1`: all hypotheses of `ShortBasisFromMoments` hold (the sum over characters
of large order is empty) and the lattice has the basis `e_1, e_2` of norm `1 ≤ e^{84}`. -/
theorem shortBasis_instance :
    let S : Finset (Fin 2 → ℕ) := {fun _ => 1}
    (2 ≤ 2 ∧ 0 ≤ 2 ∧ ((1 : ℕ) : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod 1)) ∧
      (∀ H : ℕ, Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ H →
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 =>
            Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (avgR S (fun b => ‖Fchar χ H 2 b‖ ^ 2)) ≤
            ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * (H : ℝ) ^ 2)) ∧
    (S.filter (fun b => HasShortBasis (2 + 0) (InRel 1 2 0 b (fun j => j.elim0))
        (Real.exp (42 * (((2 : ℕ) : ℝ) + (0 : ℕ)))))).card = S.card := by
  intro S
  refine ⟨⟨le_refl _, Nat.zero_le _, ?_, ⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, ?_⟩
  · simp only [Nat.cast_one]; exact (Real.one_le_exp (by positivity))
  · intro b _ i; exact isUnit_of_subsingleton _
  · intro H hH
    have : Finset.univ.filter (fun χ : DirichletCharacter ℂ 1 =>
        Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun χ _ => ?_
      rw [dirichlet_one_subsingleton χ, orderOf_one]
      simp only [Nat.cast_one, not_le]
      calc (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
        _ ≤ Real.exp (10 * ((2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
    rw [this, Finset.sum_empty]
    positivity
  · rw [Finset.filter_true_of_mem]
    intro b _
    refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro i; exact Subsingleton.elim _ _
    · intro i
      have : ∑ j : Fin 2, (((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ)) ^ 2 = 1 := by
        fin_cases i <;> simp
      rw [this, Real.sqrt_one]; exact Real.one_le_exp (by positivity)
    · intro v _
      refine ⟨v, ?_⟩
      funext j
      simp [Finset.sum_apply]

/-- Without the moment bound the conclusion fails: for `d ≥ 45` there are `N ≤ e^{d²}` and `x`
(a generator of `(ℤ/Nℤ)^×`) such that, for `b = (1, ..., 1)`, the lattice has no basis of
vectors of norm `≤ e^{42 (d+1)}`. -/
theorem no_short_basis (d : ℕ) (hd : 45 ≤ d) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin 1 → (ZMod N)ˣ), (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧
      ¬ HasShortBasis (d + 1) (InRel N d 1 (fun _ => 1) x) (Real.exp (42 * ((d : ℝ) + (1 : ℕ)))) := by
  set E : ℝ := Real.exp (42 * ((d : ℝ) + (1 : ℕ))) with hE
  have hE1 : (1 : ℝ) ≤ E := Real.one_le_exp (by positivity)
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (⌈E⌉₊ + 1) (by omega)
  have hceil : (⌈E⌉₊ : ℝ) < E + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpE : E + 1 < p := by
    have : ((⌈E⌉₊ + 1 : ℕ) : ℝ) < p := by exact_mod_cast hp1
    have h2 : E ≤ ⌈E⌉₊ := Nat.le_ceil _
    push_cast at this; linarith
  have hpexp : (p : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) := by
    have h1 : (p : ℝ) ≤ 2 * ((⌈E⌉₊ : ℝ) + 1) := by exact_mod_cast hp2
    have hd45 : (45 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (d : ℝ) ^ 2 = 42 * ((d : ℝ) + (1 : ℕ)) + ((d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ))) := by ring
    have h3 : (6 : ℝ) ≤ Real.exp ((d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ))) := by
      have := Real.add_one_le_exp ((d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ)))
      have : (5 : ℝ) ≤ (d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ)) := by push_cast; nlinarith
      linarith [Real.add_one_le_exp ((d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ)))]
    have h4 : Real.exp ((d : ℝ) ^ 2) = E * Real.exp ((d : ℝ) ^ 2 - 42 * ((d : ℝ) + (1 : ℕ))) := by
      rw [hE, ← Real.exp_add]; congr 1
    rw [h4]
    nlinarith
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  refine ⟨p, inferInstance, fun _ => g, hpexp, ?_⟩
  rintro ⟨gg, hg1, hg2, hg3⟩
  have hrel : ∀ v : Fin (d + 1) → ℤ, InRel p d 1 (fun _ => 1) (fun _ => g) v ↔
      g ^ v (Fin.natAdd d 0) = 1 := by
    intro v
    unfold InRel
    have h1 : unitOf p 1 = 1 := by
      unfold unitOf; rw [dif_pos (by simp)]; ext; simp
    simp [h1]
  have hdvd : ∀ v : Fin (d + 1) → ℤ, InRel p d 1 (fun _ => 1) (fun _ => g) v →
      ((p - 1 : ℕ) : ℤ) ∣ v (Fin.natAdd d 0) := by
    intro v hv
    rw [hrel] at hv
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hv
  set e0 : Fin (d + 1) := Fin.natAdd d 0 with he0
  have hw : InRel p d 1 (fun _ => 1) (fun _ => g) (Pi.single e0 ((p - 1 : ℕ) : ℤ)) := by
    rw [hrel]
    rw [Pi.single_eq_same, ← hord, zpow_natCast]
    exact pow_orderOf_eq_one g
  obtain ⟨c, hc⟩ := hg3 _ hw
  have hp2' : 2 ≤ p := hp.two_le
  have hpos : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    have : 1 ≤ p - 1 := by omega
    exact_mod_cast (by omega : p - 1 ≠ 0)
  have hex : ∃ i, gg i e0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := congrFun hc e0
    simp [Finset.sum_apply, hcon] at this
    exact absurd this (by omega)
  obtain ⟨i, hi⟩ := hex
  have hdv := hdvd _ (hg1 i)
  have hge : ((p - 1 : ℕ) : ℤ) ≤ |gg i e0| := by
    have := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs _ _).mpr hdv)
    exact this
  have hnorm : |((gg i e0 : ℤ) : ℝ)| ≤ Real.sqrt (∑ j, ((gg i j : ℤ) : ℝ) ^ 2) := by
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => ((gg i j : ℤ) : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ e0)
  have h1 := (hg2 i)
  have h2 : (((p - 1 : ℕ) : ℤ) : ℝ) ≤ |((gg i e0 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hge
  have h3 : ((p - 1 : ℕ) : ℝ) ≤ E := by
    have := h2.trans (hnorm.trans h1)
    simpa using this
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  linarith

/-- Without the moment bound `ShortBasisFromMoments` fails, for every constant `K`. -/
theorem shortBasis_needs_moments (K : ℝ) :
    ∃ (N : ℕ) (_ : NeZero N) (d r : ℕ) (x : Fin r → (ZMod N)ˣ) (S : Finset (Fin d → ℕ)),
      2 ≤ d ∧ r ≤ d ∧ (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) ∧
      ¬ ((1 - K * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ) ≤
        ((S.filter (fun b => HasShortBasis (d + r) (InRel N d r b x)
          (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) := by
  set d : ℕ := max 45 (⌈|K|⌉₊ + 1) with hd
  have hd45 : 45 ≤ d := le_max_left _ _
  obtain ⟨N, hN, x, hNle, hno⟩ := no_short_basis d hd45
  refine ⟨N, hN, d, 1, x, {fun _ => 1}, by omega, by omega, hNle, ⟨_, Finset.mem_singleton_self _⟩,
    ?_, ?_⟩
  · intro b hb i
    rw [Finset.mem_singleton] at hb; subst hb
    simp
  · have hempty : (({fun _ => 1} : Finset (Fin d → ℕ)).filter (fun b => HasShortBasis (d + 1)
        (InRel N d 1 b x) (Real.exp (42 * ((d : ℝ) + (1 : ℕ)))))) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun b hb => ?_
      rw [Finset.mem_singleton] at hb; subst hb
      exact hno
    rw [hempty]
    have hd1 : 1 ≤ d := by omega
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hq := inv_rpow_le d hd1
    have hq0 : 0 ≤ (d : ℝ) ^ (-(d : ℝ)) := (Real.rpow_pos_of_pos hdpos _).le
    have hKd : |K| < d := by
      have : ⌈|K|⌉₊ + 1 ≤ d := le_max_right _ _
      have h2 : |K| ≤ ⌈|K|⌉₊ := Nat.le_ceil _
      have : ((⌈|K|⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast this
      push_cast at this; linarith
    have hK : K * (d : ℝ) ^ (-(d : ℝ)) < 1 := by
      calc K * (d : ℝ) ^ (-(d : ℝ)) ≤ |K| * (d : ℝ) ^ (-(d : ℝ)) := by gcongr; exact le_abs_self _
        _ ≤ |K| * (1 / d) := by gcongr
        _ < 1 := by rw [mul_one_div, div_lt_one hdpos]; exact hKd
    simp only [Finset.card_empty, Nat.cast_zero, Finset.card_singleton, Nat.cast_one, mul_one,
      not_le]
    linarith

#print axioms shortBasis_instance
#print axioms no_short_basis
#print axioms shortBasis_needs_moments

end MultiFactor
