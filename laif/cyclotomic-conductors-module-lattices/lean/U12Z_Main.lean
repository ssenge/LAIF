import U12Z_Count

/-!
# Lemma 14. Uniqueness with bounded coefficients

The probability space is the uniform distribution on all m by d matrices over R/qR.
The exceptional event quantifies over all right hand sides simultaneously.
The counting primitives are cardinalities of finite sets, products and fibres.
There is no running time term.
-/

open Targets U12L12

namespace U12Z

noncomputable section

set_option maxHeartbeats 800000

variable (c : ℕ) [NeZero c] (q : ℕ)

/-- Two distinct bounded solutions for the same right hand side. -/
def collision (d m Bs Be : ℕ) (A : Matrix (Fin m) (Fin d) (Rq c q)) : Prop :=
  ∃ (u : Fin m → Rq c q) (s : Fin d → Rc c) (e : Fin m → Rc c)
      (s' : Fin d → Rc c) (e' : Fin m → Rc c),
    (s, e) ≠ (s', e') ∧
    (∀ j, CoefBound c Bs (s j)) ∧ (∀ i, CoefBound c Be (e i)) ∧
    (∀ j, CoefBound c Bs (s' j)) ∧ (∀ i, CoefBound c Be (e' i)) ∧
    LamAmap c q d m A (Fin.append s e) = u ∧
    LamAmap c q d m A (Fin.append s' e') = u

lemma sub_bound {B : ℕ} {x y : Rc c} (hx : CoefBound c B x) (hy : CoefBound c B y) :
    CoefBound c (2 * B) (x - y) := by
  intro i
  have hx' := abs_le.mp (hx i)
  have hy' := abs_le.mp (hy i)
  have h : coef c (x - y) i = coef c x i - coef c y i := by simp [coef]
  rw [h, abs_le]
  omega

lemma small_zero {B : ℕ} (hB : 2 * B < q) (z : Rc c) (hb : CoefBound c (2 * B) z)
    (hz : Ideal.Quotient.mk (qI c q) z = 0) : z = 0 := by
  have hd : (q : Rc c) ∣ z :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hdiv : ∀ i, (q : ℤ) ∣ coef c z i := by
    obtain ⟨w, hw⟩ := hd
    have e : z = (q : ℤ) • w := by rw [hw]; simp
    intro i
    refine ⟨coef c w i, ?_⟩
    rw [e]
    unfold coef
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h := CycC.lemma14_zero q B (by exact_mod_cast hB) (coef c z) hdiv
    (fun i => by simpa using hb i)
  apply coef_ext c
  intro i
  simpa [coef] using congrFun h i

lemma subtract_rows {d m : ℕ} (A : Matrix (Fin m) (Fin d) (Rq c q))
    (s s' : Fin d → Rc c) (e e' : Fin m → Rc c)
    (he : LamAmap c q d m A (Fin.append s e) = LamAmap c q d m A (Fin.append s' e'))
    (i : Fin m) :
    rowMap c q (fun j => s j - s' j) (A i) =
      Ideal.Quotient.mk (qI c q) (e' i - e i) := by
  have h := congrFun he i
  simp only [LamAmap, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right] at h
  simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add]
  exact h.trans (add_comm _ _)

/-- Subtraction eliminates the right hand side. A zero secret difference would
force the error difference to vanish coefficient by coefficient. -/
lemma collision_equation {d m Bs Be : ℕ} (hB : 2 * Be < q)
    (A : Matrix (Fin m) (Fin d) (Rq c q)) (h : collision c q d m Bs Be A) :
    ∃ p : Pairs c d m Bs Be, equation c q p A := by
  obtain ⟨u, s, e, s', e', hne, hs, he, hs', he', hu, hu'⟩ := h
  have hrow := subtract_rows c q A s s' e e' (hu.trans hu'.symm)
  have hx : ∃ j, s j - s' j ≠ 0 := by
    by_contra! hzero
    have hss : s = s' := funext fun j => sub_eq_zero.mp (hzero j)
    have hee : e' = e := by
      funext i
      apply sub_eq_zero.mp
      apply small_zero c q hB _ (sub_bound c (he' i) (he i))
      rw [← hrow i]
      simp [rowMap, hzero]
    exact hne (Prod.ext hss hee.symm)
  let x : Secrets c d Bs := ⟨fun j => ⟨s j - s' j, sub_bound c (hs j) (hs' j)⟩, hx⟩
  let y : Fin m → Box c Be := fun i => ⟨e' i - e i, sub_bound c (he' i) (he i)⟩
  exact ⟨(x, y), hrow⟩

/-- The probability of a collision is at most the sum of the probabilities
of the equations indexed by bounded difference pairs. -/
lemma collision_union [Finite (Rq c q)] (d m Bs Be : ℕ) (hB : 2 * Be < q)
    [Fintype (Pairs c d m Bs Be)] :
    prob (Matrix (Fin m) (Fin d) (Rq c q)) (collision c q d m Bs Be) ≤
      ∑ p : Pairs c d m Bs Be, prob (Matrix (Fin m) (Fin d) (Rq c q)) (equation c q p) := by
  classical
  let M := Matrix (Fin m) (Fin d) (Rq c q)
  let E := fun p : Pairs c d m Bs Be => {A : M // equation c q p A}
  let D := {A : M // collision c q d m Bs Be A}
  have hw (a : D) : ∃ p : Pairs c d m Bs Be, equation c q p a.val :=
    collision_equation c q hB _ a.property
  choose p hp using hw
  let f : D → Sigma E := fun a => ⟨p a, a.val, hp a⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : Sigma E => t.2.val) hab)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hc
  unfold prob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_sum] at hc'
  exact hc'

/-- Lemma 14. For a uniform A, the probability that some instance (A,u) has
two distinct solutions with the prescribed bounds on all power basis
coefficients is at most (4Bs+1)^(dn) ((4Be+1) 2Bs τ √n / (ν q))^(mn). -/
theorem lemma14 (d m Bs Be : ℕ) (hc : 3 ≤ c) (hB : 2 * Be < q) :
    prob (Matrix (Fin m) (Fin d) (Rq c q)) (collision c q d m Bs Be) ≤
      (4 * (Bs : ℝ) + 1) ^ (d * c.totient) *
        ((4 * (Be : ℝ) + 1) * 2 * Bs * tauC c * Real.sqrt c.totient /
          (CycC.nu c * q)) ^ (m * c.totient) := by
  classical
  have hq : 0 < q := by omega
  letI : Finite (Rq c q) := finite_quot_Rc c (qI c q) (U12L13.qI_ne_bot (Kc c) hq.ne')
  letI := Fintype.ofFinite (Pairs c d m Bs Be)
  let t := 2 * (Bs : ℝ) * tauC c * Real.sqrt c.totient / (CycC.nu c * q)
  have ht : 0 ≤ t := by
    have hν := CycC.nu_pos c (discrFormula c)
    have hτ : 0 ≤ tauC c := Real.sqrt_nonneg _
    unfold t
    positivity
  have hp : (Nat.card (Pairs c d m Bs Be) : ℝ) ≤
      (4 * (Bs : ℝ) + 1) ^ (d * c.totient) * (4 * (Be : ℝ) + 1) ^ (m * c.totient) := by
    exact_mod_cast card_pairs c d m Bs Be
  refine (collision_union c q d m Bs Be hB).trans ?_
  calc
    _ ≤ ∑ _p : Pairs c d m Bs Be, t ^ (m * c.totient) :=
      Finset.sum_le_sum fun p _ => equation_bound c q hq p
    _ = (Nat.card (Pairs c d m Bs Be) : ℝ) * t ^ (m * c.totient) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hp (pow_nonneg ht (m * c.totient))).trans ?_
      rw [mul_assoc, ← mul_pow]
      have he : (4 * (Be : ℝ) + 1) * t =
          (4 * (Be : ℝ) + 1) * 2 * Bs * tauC c * Real.sqrt c.totient / (CycC.nu c * q) := by
        unfold t
        ring
      rw [he]

/-- At conductor 3 the bounds Bs = Be = 1 are admissible modulo 101.
Modulo 1 with Bs = 0 and Be = 1 every matrix has a collision, whereas
the numerical upper bound is zero. -/
theorem lemma14_nonvacuity :
    (3 ≤ (3 : ℕ) ∧ 2 * 1 < (101 : ℕ) ∧
      prob (Matrix (Fin 1) (Fin 1) (Rq 3 101)) (collision 3 101 1 1 1 1) ≤
        (4 * (1 : ℝ) + 1) ^ (1 * Nat.totient 3) *
          ((4 * (1 : ℝ) + 1) * 2 * 1 * tauC 3 * Real.sqrt (Nat.totient 3) /
            (CycC.nu 3 * 101)) ^ (1 * Nat.totient 3)) ∧
    (¬ 2 * 1 < (1 : ℕ)) ∧
    ¬ prob (Matrix (Fin 1) (Fin 1) (Rq 3 1)) (collision 3 1 1 1 0 1) ≤
        (4 * (0 : ℝ) + 1) ^ (1 * Nat.totient 3) *
          ((4 * (1 : ℝ) + 1) * 2 * 0 * tauC 3 * Real.sqrt (Nat.totient 3) /
            (CycC.nu 3 * 1)) ^ (1 * Nat.totient 3) := by
  refine ⟨⟨le_rfl, by norm_num, ?_⟩, by norm_num, ?_⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using lemma14 3 101 1 1 1 1 le_rfl (by norm_num)
  · let M := Matrix (Fin 1) (Fin 1) (Rq 3 1)
    have hcard : Nat.card (Rq 3 1) = 1 := by rw [card_residues, one_pow]
    haveI : Finite (Rq 3 1) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
    haveI : Subsingleton (Rq 3 1) := by
      letI := Fintype.ofFinite (Rq 3 1)
      apply Fintype.card_le_one_iff_subsingleton.mp
      rw [← Nat.card_eq_fintype_card, hcard]
    let i : Fin (Nat.totient 3) := ⟨0, by decide⟩
    let b := pbasis 3 i
    have hb : CoefBound 3 1 b := by
      intro j
      simp only [coef, b, Module.Basis.repr_self_apply]
      split <;> norm_num
    have hzero (B : ℕ) : CoefBound 3 B 0 := by
      intro j
      simp [coef]
    have hall (A : M) : collision 3 1 1 1 0 1 A := by
      refine ⟨0, 0, 0, 0, (fun _ => b), ?_, fun _ => hzero 0, fun _ => hzero 1,
        fun _ => hzero 0, fun _ => hb, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      intro h
      have hh : (0 : Rc 3) = b := congrFun (congrArg Prod.snd h) 0
      exact (pbasis 3).ne_zero i hh.symm
    haveI : Nonempty {A : M // collision 3 1 1 1 0 1 A} := ⟨⟨0, hall 0⟩⟩
    have hpos : 0 < prob M (collision 3 1 1 1 0 1) :=
      div_pos (by exact_mod_cast (Nat.card_pos (α := {A : M // collision 3 1 1 1 0 1 A})))
        (by exact_mod_cast (Nat.card_pos (α := M)))
    rw [not_le]
    simpa [show Nat.totient 3 = 2 by decide] using hpos

end
end U12Z
