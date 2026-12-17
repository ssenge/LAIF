import U08X_Generic
import U08T2_Main
import LegHPost

/-! # Character tables, offsets and independent tests -/

open Finset Polynomial LegG U08T2
noncomputable section
namespace U08X

/-- The degree four case of [17, Theorem 5.41] with character order two. -/
def QuarticBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ f : (ZMod p)[X], f.Monic → f.natDegree = 4 →
    (¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f = C c * g ^ 2) →
    |∑ a : ZMod p, (quadraticChar (ZMod p) (f.eval a) : ℝ)| ≤ 3 * Real.sqrt p

variable {p : ℕ} [Fact p.Prime]

theorem quartic_of_weil (h : WeilBound) (hp : p ≠ 2) : QuarticBound p := by
  classical
  intro f hf hd hn
  let g := f.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  refine (h p hp f g.roots.toFinset.card hf hn rfl).trans ?_
  have h4 : g.roots.toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' g).trans (by
      unfold g; rw [natDegree_map, hd]))
  have h4' : (g.roots.toFinset.card : ℝ) ≤ 4 := by exact_mod_cast h4
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

def table (s D x : ZMod p) : ℤ := quadraticChar (ZMod p) ((x + s) ^ 2 - D)

/-- The character table determines the pair by interpolation of the half powers. -/
theorem table_unique (hp : p ≠ 2) {s D a E : ZMod p} (hD : D ≠ 0)
    (h : ∀ x, table s D x = table a E x) : (s,D) = (a,E) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  have he : qpoly s D ^ (p / 2) = qpoly a E ^ (p / 2) := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : ZMod p => x) (fun _ _ h => h) ?_ ?_
    · intro x
      have hh := congrArg (fun z : ℤ => (z : ZMod p)) (h x)
      simp only [table, quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card] at hh
      simpa only [id_eq, eval_pow, qpoly_eval] using hh
    · rw [natDegree_pow, natDegree_pow, qpoly_natDegree, qpoly_natDegree, ZMod.card]
      obtain ⟨k, hk⟩ := ho
      omega
  have hdvd : qpoly s D ∣ qpoly a E := by
    apply ((qpoly_squarefree hp hD s).dvd_pow_iff_dvd (show p / 2 ≠ 0 by omega)).mp
    rw [← he]
    exact dvd_pow_self _ (by omega)
  have heq := eq_of_monic_of_dvd_of_natDegree_le (qpoly_monic s D) (qpoly_monic a E)
    hdvd (by rw [qpoly_natDegree, qpoly_natDegree])
  by_contra hn
  apply qpoly_not_sq' hp hD hn
  exact ⟨1, qpoly s D, by rw [heq, map_one, one_mul, sq]⟩

theorem leg_eq (hp : p ≠ 2) (x y : ZMod p) :
    LegH.legVal x = LegH.legVal y ↔ quadraticChar (ZMod p) x = quadraticChar (ZMod p) y := by
  have h : (1 : ZMod p) ≠ -1 := by
    intro e
    apply two_ne_zero_zmod hp
    linear_combination e
  unfold LegH.legVal
  rcases chi_cases x with hx | hx | hx <;> rcases chi_cases y with hy | hy | hy <;>
    rw [hx, hy] <;> norm_num [h, Ne.symm h]

theorem agreement (hw : QuarticBound p) (hp : 17 ≤ p) {s D a E : ZMod p} (hD : D ≠ 0)
    (hne : (s,D) ≠ (a,E)) :
    (((univ : Finset (ZMod p)).filter fun x => table s D x = table a E x).card : ℝ)
      ≤ 99 / 100 * p := by
  have hp2 : p ≠ 2 := by omega
  have hsum := hw _ ((qpoly_monic s D).mul (qpoly_monic a E))
    (by rw [natDegree_mul (qpoly_monic s D).ne_zero (qpoly_monic a E).ne_zero,
            qpoly_natDegree, qpoly_natDegree]) (qpoly_not_sq' hp2 hD hne)
  simp only [eval_mul, qpoly_eval] at hsum
  let u := fun x : ZMod p => (x + s) ^ 2 - D
  let v := fun x : ZMod p => (x + a) ^ 2 - E
  let χ := quadraticChar (ZMod p)
  have hpoint : ∀ x, 2 * (if table s D x = table a E x then (1 : ℝ) else 0) ≤
      (χ (u x * v x) : ℝ) + 1 + 2 * (if u x = 0 ∧ v x = 0 then 1 else 0) := by
    intro x
    change 2 * (if χ (u x) = χ (v x) then (1 : ℝ) else 0) ≤ _
    simp only [map_mul, ← quadraticChar_eq_zero_iff (a := u x), ← quadraticChar_eq_zero_iff (a := v x)]
    unfold χ
    rcases chi_cases (u x) with hx | hx | hx <;> rcases chi_cases (v x) with hy | hy | hy <;>
      rw [hx, hy] <;> norm_num
  have hcount := sum_le_sum (s := univ) (fun x _ => hpoint x)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter] at hcount
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card] at hcount
  have hz : ((univ.filter fun x => u x = 0 ∧ v x = 0).card : ℝ) ≤ 1 := by
    exact_mod_cast common_zero_le hp2 hne
  refine le_trans ?_ (beta_le p (by exact_mod_cast hp))
  have hs : (∑ x, (χ (u x * v x) : ℝ)) ≤ 3 * Real.sqrt p := (abs_le.mp hsum).2
  linarith only [hcount, hz, hs]

def offsets (p : ℕ) := ⌈200 * (Real.log p + 1)⌉₊

abbrev Draw (p n : ℕ) := Fin n → ZMod p

abbrev Good {m : ℕ} (s D : ZMod p) (A : Draw p m) : Prop :=
  Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)

theorem good_mass (hw : QuarticBound p) (hp : 17 ≤ p) (s : ZMod p) {D : ZMod p}
    (hD : D ≠ 0) : 1 / 2 ≤ (Law.uniform (Draw p (offsets p))).prob (Good s D) := by
  classical
  let m := offsets p
  let c := ⌊99 / 100 * (p : ℝ)⌋₊
  have hc : ∀ x y : ZMod p, x ≠ y →
      (univ.filter fun a => table s D (x + a) = table s D (y + a)).card ≤ c := by
    intro x y hxy
    apply Nat.le_floor
    have hn : (x+s,D) ≠ (y+s,D) := fun e => hxy (add_right_cancel (congrArg Prod.fst e))
    refine le_trans (le_of_eq ?_) (agreement hw hp hD hn)
    congr 2
    ext a
    simp only [mem_filter, table, add_assoc, add_left_comm, add_comm]
  have hb : (univ.filter fun A : Draw p m => ¬ Good s D A).card ≤ p ^ 2 * c ^ m := by
    have h := LegendreRecon.card_not_injective_le (table s D) m c hc
    rw [ZMod.card] at h
    exact h
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := pow_small p (by linarith) m (Nat.le_ceil _)
  have hbad : 2 * ((univ.filter fun A : Draw p m => ¬ Good s D A).card : ℝ) ≤ (p : ℝ) ^ m := by
    have hb' := (Nat.cast_le (α := ℝ)).mpr hb
    push_cast at hb'
    have hc' : (c : ℝ) ≤ 99 / 100 * p := Nat.floor_le (by positivity)
    calc
      _ ≤ 2 * ((p : ℝ) ^ 2 * (99 / 100 * p) ^ m) := by
        exact mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hc' m) (by positivity))) (by norm_num)
      _ = 2 * ((p : ℝ) ^ 2 * (99 / 100 : ℝ) ^ m) * (p : ℝ) ^ m := by rw [mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (p : ℝ) ^ m)).trans_eq (one_mul _)
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Draw p m))) (Good s D)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  have hsum := congrArg (fun n : ℕ => (n : ℝ)) hcard
  push_cast at hsum
  have hpos : 0 < (p : ℝ) ^ m := pow_pos (by linarith only [hpR]) _
  change 1 / 2 ≤ (Law.uniform (Draw p m)).prob (Good s D)
  rw [Law.uniform_prob, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, one_div ((p : ℝ) ^ m),
    inv_mul_eq_div, le_div_iff₀ hpos]
  linarith only [hsum, hbad]

def Pass {r : ℕ} (s D a E : ZMod p) (X : Draw p r) : Prop :=
  ∀ i, table a E (X i) = table s D (X i)

theorem pass_mass (hw : QuarticBound p) (hp : 17 ≤ p) {s D a E : ZMod p}
    (hD : D ≠ 0) (hn : (a,E) ≠ (s,D)) :
    (Law.uniform (Draw p (numTests p))).prob (Pass s D a E) ≤ 1 / (16 * p) := by
  classical
  let S := univ.filter fun x => table s D x = table a E x
  have ht : (univ : Finset (Draw p (numTests p))).filter (Pass s D a E) =
      Fintype.piFinset (fun _ : Fin (numTests p) => S) := by
    ext X
    simp [Fintype.mem_piFinset, Pass, S, eq_comm]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Law.uniform_prob, ht, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, Nat.cast_pow, one_div ((p : ℝ) ^ numTests p),
    inv_mul_eq_div, div_le_iff₀ (pow_pos hp0 _)]
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ (S.card : ℝ)) (agreement hw hp hD hn.symm)
    (numTests p)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (numTests_pass (Fact.out : p.Prime).one_lt.le) (by positivity)

end U08X
