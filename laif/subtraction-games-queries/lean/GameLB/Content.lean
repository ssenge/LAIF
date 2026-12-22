import GameLB.Main

/-!
# Content of the statements

* `adversaryBound`: the hypothesis `AdversaryBound` holds, so the lower bounds hold without it
  (`theorem1_unconditional`, `corollary2_lower_unconditional`).
* For one stone there is a correct algorithm with one query (`computes_one`), the hypothesis of Theorem 3 holds
  (`conversion_one`), and so the hypotheses of the main theorems hold together (`main_instance`).
* An algorithm without queries is wrong (`no_query_fails`).
-/

namespace GameLB

open Finset

/-! ## The adversary bound -/

section Adversary

variable {I E : Type} [Fintype I] [DecidableEq I] (A : Algo I E)

/-- The inner product of two states. -/
noncomputable def overlap (x y : I → Bool) (t : ℕ) : ℂ := inner ℂ (A.state x t) (A.state y t)

theorem norm_state (x : I → Bool) (t : ℕ) : ‖A.state x t‖ = 1 := by
  induction t with
  | zero => simp [Algo.state]
  | succ t ih => simp [Algo.state, ih]

theorem sum_sq_state (x : I → Bool) (t : ℕ) : ∑ b, ‖(A.state x t) b‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, norm_state, one_pow]

/-- The weight of the state on the query index `i`. -/
noncomputable def queryWeight (x : I → Bool) (t : ℕ) (i : I) : ℝ :=
  ∑ p : Bool × A.W, ‖(A.state x t) (some i, p)‖ ^ 2

theorem sum_queryWeight_le (x : I → Bool) (t : ℕ) : ∑ i, queryWeight A x t i ≤ 1 := by
  rw [← sum_sq_state A x t, Fintype.sum_prod_type, Fintype.sum_option]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)

theorem queryWeight_nonneg (x : I → Bool) (t : ℕ) (i : I) : 0 ≤ queryWeight A x t i :=
  sum_nonneg fun _ _ => by positivity

theorem oracle_apply (x : I → Bool) (v : EuclideanSpace ℂ (Option I × Bool × A.W)) (o : Option I)
    (p : Bool × A.W) : (A.oracle x v) (o, p) = v (o, xor p.1 (o.elim false x), p.2) := rfl

/-- One query changes the inner product only on the indices where the inputs differ. -/
theorem overlap_step (x y : I → Bool) (t : ℕ) (c : ℝ) (hc : 0 < c) :
    ‖overlap A x y (t + 1) - overlap A x y t‖ ≤
      ∑ i, if x i ≠ y i then c * queryWeight A x t i + queryWeight A y t i / c else 0 := by
  set u := A.state x t with hu
  set v := A.state y t with hv
  have h1 : overlap A x y (t + 1) = ∑ o, ∑ p : Bool × A.W,
      inner ℂ ((A.oracle x u) (o, p)) ((A.oracle y v) (o, p)) := by
    unfold overlap
    rw [Algo.state, Algo.state, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type]
  have h2 : overlap A x y t = ∑ o, ∑ p : Bool × A.W, inner ℂ (u (o, p)) (v (o, p)) := by
    unfold overlap
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [h1, h2, ← sum_sub_distrib, Fintype.sum_option]
  have h0 : (∑ p : Bool × A.W, inner ℂ ((A.oracle x u) (none, p)) ((A.oracle y v) (none, p))) -
      ∑ p : Bool × A.W, inner ℂ (u (none, p)) (v (none, p)) = 0 := by
    rw [sub_eq_zero]
    refine sum_congr rfl fun p _ => ?_
    simp [oracle_apply]
  rw [h0, zero_add]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
  -- the block of one query index
  have flipsum : ∀ (z : I → Bool) (F : Bool × A.W → ℝ),
      ∑ p : Bool × A.W, F (xor p.1 (z i), p.2) = ∑ p, F p := by
    intro z F
    refine Fintype.sum_bijective (fun p : Bool × A.W => (xor p.1 (z i), p.2)) ?_ _ _ (fun _ => rfl)
    exact Function.Involutive.bijective (fun p => by simp)
  split_ifs with hi
  swap
  · have hxy : x i = y i := not_not.1 hi
    have : (∑ p : Bool × A.W, inner ℂ ((A.oracle x u) (some i, p)) ((A.oracle y v) (some i, p))) =
        ∑ p : Bool × A.W, inner ℂ (u (some i, p)) (v (some i, p)) := by
      refine Fintype.sum_bijective (fun p : Bool × A.W => (xor p.1 (x i), p.2))
        (Function.Involutive.bijective (fun p => by simp)) _ _ (fun p => ?_)
      simp [oracle_apply, hxy]
    rw [this, sub_self, norm_zero]
  have amgm : ∀ a b : ℂ, ‖inner ℂ a b‖ ≤ (c * ‖a‖ ^ 2 + ‖b‖ ^ 2 / c) / 2 := by
    intro a b
    refine le_trans (norm_inner_le_norm a b) ?_
    have : 0 ≤ (c * ‖a‖ - ‖b‖) ^ 2 / c := by positivity
    have e : (c * ‖a‖ - ‖b‖) ^ 2 / c = c * ‖a‖ ^ 2 + ‖b‖ ^ 2 / c - 2 * (‖a‖ * ‖b‖) := by
      field_simp
      ring
    linarith
  have bound : ∀ f g : Bool × A.W → ℂ,
      ‖∑ p, inner ℂ (f p) (g p)‖ ≤ (c * ∑ p, ‖f p‖ ^ 2 + (∑ p, ‖g p‖ ^ 2) / c) / 2 := by
    intro f g
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum fun p _ => amgm (f p) (g p)) (le_of_eq ?_))
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_div]
  have nx : ∑ p : Bool × A.W, ‖(A.oracle x u) (some i, p)‖ ^ 2 = queryWeight A x t i :=
    flipsum x (fun p => ‖u (some i, p)‖ ^ 2)
  have ny : ∑ p : Bool × A.W, ‖(A.oracle y v) (some i, p)‖ ^ 2 = queryWeight A y t i :=
    flipsum y (fun p => ‖v (some i, p)‖ ^ 2)
  have b1 := bound (fun p => (A.oracle x u) (some i, p)) (fun p => (A.oracle y v) (some i, p))
  have b2 := bound (fun p => u (some i, p)) (fun p => v (some i, p))
  rw [nx, ny] at b1
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add b1 b2) (le_of_eq ?_))
  change _ + (c * queryWeight A x t i + queryWeight A y t i / c) / 2 = _
  ring

/-- Two inputs with different outputs end in states with small inner product. -/
theorem overlap_final [DecidableEq E] (x y : I → Bool) (T : ℕ) (e e' : E) (he : e ≠ e')
    (hx : 2 / 3 ≤ A.prob x T e) (hy : 2 / 3 ≤ A.prob y T e') : ‖overlap A x y T‖ ≤ 17 / 18 := by
  set u := A.state x T with hu
  set v := A.state y T with hv
  set S := univ.filter (fun b => A.out b = e) with hS
  have split : ∀ F : Option I × Bool × A.W → ℝ, ∑ b ∈ S, F b + ∑ b ∈ Sᶜ, F b = ∑ b, F b :=
    fun F => sum_add_sum_compl S F
  have hp : 2 / 3 ≤ ∑ b ∈ S, ‖u b‖ ^ 2 := by
    rw [hS, sum_filter]; exact hx
  have hp' : ∑ b ∈ S, ‖u b‖ ^ 2 + ∑ b ∈ Sᶜ, ‖u b‖ ^ 2 = 1 := by
    rw [split, sum_sq_state]
  have hq' : ∑ b ∈ S, ‖v b‖ ^ 2 + ∑ b ∈ Sᶜ, ‖v b‖ ^ 2 = 1 := by
    rw [split, sum_sq_state]
  have hq : 2 / 3 ≤ ∑ b ∈ Sᶜ, ‖v b‖ ^ 2 := by
    refine le_trans hy ?_
    unfold Algo.prob
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun _ _ _ => by positivity)
    rw [mem_compl, hS, mem_filter]
    rintro ⟨-, h⟩
    exact he (h.symm.trans (mem_filter.1 hb).2)
  have h0 : ‖overlap A x y T‖ ≤ ∑ b, ‖u b‖ * ‖v b‖ := by
    unfold overlap
    rw [PiLp.inner_apply]
    exact le_trans (norm_sum_le _ _) (sum_le_sum fun b _ => norm_inner_le_norm _ _)
  have amgm : ∀ (s : Finset (Option I × Bool × A.W)) (c : ℝ), 0 < c →
      ∑ b ∈ s, ‖u b‖ * ‖v b‖ ≤ (c * ∑ b ∈ s, ‖u b‖ ^ 2 + (∑ b ∈ s, ‖v b‖ ^ 2) / c) / 2 := by
    intro s c hc
    rw [mul_sum, sum_div, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun b _ => ?_
    have : 0 ≤ (c * ‖u b‖ - ‖v b‖) ^ 2 / c := by positivity
    have e : (c * ‖u b‖ - ‖v b‖) ^ 2 / c = c * ‖u b‖ ^ 2 + ‖v b‖ ^ 2 / c - 2 * (‖u b‖ * ‖v b‖) := by
      field_simp
      ring
    linarith
  -- weights `7/10` and `10/7`, close to `1/√2` and `√2`
  have a1 := amgm S (7 / 10) (by norm_num)
  have a2 := amgm Sᶜ (10 / 7) (by norm_num)
  rw [← split] at h0
  linarith

end Adversary

/-- The adversary bound [2] in the form used here. -/
theorem adversaryBound : AdversaryBound := by
  intro I D _ _ _ x f X Y R _ m m' l l' hX hY hf hm hm' hl hl' A T hA
  rcases Nat.eq_zero_or_pos (m * m') with h0 | h0
  · have : ((m : ℝ) * m') = 0 := by exact_mod_cast h0
    simp [this]
  rcases Nat.eq_zero_or_pos (l * l') with h1 | h1
  · have : ((l : ℝ) * l') = 0 := by exact_mod_cast h1
    simp [this]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_mul_pos_right h0
  have hm'pos : (0 : ℝ) < m' := by exact_mod_cast Nat.pos_of_mul_pos_left h0
  have hlpos : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_mul_pos_right h1
  have hl'pos : (0 : ℝ) < l' := by exact_mod_cast Nat.pos_of_mul_pos_left h1
  set P := (X ×ˢ Y).filter (fun p => R p.1 p.2) with hP
  set N : ℝ := (P.card : ℝ) with hN
  -- the number of related pairs, counted from both sides
  have cardX : P.card = ∑ a ∈ X, (Y.filter (fun b => R a b)).card := by
    rw [hP, card_filter, sum_product]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  have cardY : P.card = ∑ b ∈ Y, (X.filter (fun a => R a b)).card := by
    rw [hP, card_filter, sum_product_right]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  have NX : (m : ℝ) * X.card ≤ N := by
    have : m * X.card ≤ P.card := by
      rw [cardX, mul_comm]
      simpa using card_nsmul_le_sum X _ m hm
    rw [hN]; exact_mod_cast this
  have NY : (m' : ℝ) * Y.card ≤ N := by
    have : m' * Y.card ≤ P.card := by
      rw [cardY, mul_comm]
      simpa using card_nsmul_le_sum Y _ m' hm'
    rw [hN]; exact_mod_cast this
  have Npos : 0 < N :=
    lt_of_lt_of_le (mul_pos hmpos (by exact_mod_cast card_pos.2 hX)) NX
  set r : ℝ := Real.sqrt ((m * m' : ℝ) / (l * l')) with hr
  have rpos : 0 < r := Real.sqrt_pos.2 (div_pos (mul_pos hmpos hm'pos) (mul_pos hlpos hl'pos))
  set c : ℝ := r * l' / m' with hc
  have cpos : 0 < c := div_pos (mul_pos rpos hl'pos) hm'pos
  have r2 : r ^ 2 = (m * m' : ℝ) / (l * l') := Real.sq_sqrt (by positivity)
  set W : ℕ → ℝ := fun t => ∑ p ∈ P, ‖overlap A (x p.1) (x p.2) t‖ with hW
  -- one query
  have step : ∀ t, W t - W (t + 1) ≤ 2 * N / r := by
    intro t
    have s1 : W t - W (t + 1) ≤ ∑ p ∈ P, ∑ i, if x p.1 i ≠ x p.2 i then
        c * queryWeight A (x p.1) t i + queryWeight A (x p.2) t i / c else 0 := by
      simp only [hW]
      rw [← sum_sub_distrib]
      refine sum_le_sum fun p _ => le_trans ?_ (overlap_step A _ _ t c cpos)
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have split : (∑ p ∈ P, ∑ i, if x p.1 i ≠ x p.2 i then
          c * queryWeight A (x p.1) t i + queryWeight A (x p.2) t i / c else 0) =
        c * (∑ a ∈ X, ∑ i, ((Y.filter (fun b => R a b ∧ x a i ≠ x b i)).card : ℝ) * queryWeight A (x a) t i) +
        (∑ b ∈ Y, ∑ i, ((X.filter (fun a => R a b ∧ x a i ≠ x b i)).card : ℝ) * queryWeight A (x b) t i) / c := by
      have e : ∀ p : D × D, (∑ i, if x p.1 i ≠ x p.2 i then
            c * queryWeight A (x p.1) t i + queryWeight A (x p.2) t i / c else 0) =
          c * (∑ i, if x p.1 i ≠ x p.2 i then queryWeight A (x p.1) t i else 0) +
          (∑ i, if x p.1 i ≠ x p.2 i then queryWeight A (x p.2) t i else 0) / c := by
        intro p
        rw [mul_sum, sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      simp only [e]
      rw [sum_add_distrib, ← mul_sum, ← sum_div]
      congr 2
      · rw [hP, sum_filter, sum_product]
        refine sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← sum_filter, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
      · rw [hP, sum_filter, sum_product_right]
        refine sum_congr rfl fun b _ => ?_
        dsimp only
        rw [← sum_filter, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
    have side : ∀ (Z : Finset D) (k : D → I → ℕ) (n : ℕ), (∀ a ∈ Z, ∀ i, k a i ≤ n) →
        ∑ a ∈ Z, ∑ i, (k a i : ℝ) * queryWeight A (x a) t i ≤ n * Z.card := by
      intro Z k n hk
      have : ∀ a ∈ Z, ∑ i, (k a i : ℝ) * queryWeight A (x a) t i ≤ n := by
        intro a ha
        refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (hk a ha i)) (queryWeight_nonneg A _ _ _)) ?_
        rw [← mul_sum]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sum_queryWeight_le A _ _)
      refine le_trans (sum_le_sum this) (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_comm]
    have sX := side X _ l hl
    have sY := side Y _ l' hl'
    have tX : (l : ℝ) * X.card ≤ l * (N / m) := by
      refine mul_le_mul_of_nonneg_left ?_ hlpos.le
      rw [le_div_iff₀ hmpos, mul_comm]; exact NX
    have tY : (l' : ℝ) * Y.card ≤ l' * (N / m') := by
      refine mul_le_mul_of_nonneg_left ?_ hl'pos.le
      rw [le_div_iff₀ hm'pos, mul_comm]; exact NY
    refine le_trans s1 ?_
    rw [split]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_trans sX tX) cpos.le)
      (div_le_div_of_nonneg_right (le_trans sY tY) cpos.le)) (le_of_eq ?_)
    have e1 : c * (l * (N / m)) = N / r := by
      have : c * l * r = m := by
        have h3 : r ^ 2 * (l * l') = m * m' := by
          rw [r2]; field_simp
        rw [hc]
        field_simp
        linear_combination h3
      rw [← this]
      field_simp
    have e2 : l' * (N / m') / c = N / r := by
      rw [hc]
      field_simp
    rw [e1, e2]
    ring
  have start : W 0 = N := by
    have : ∀ p ∈ P, ‖overlap A (x p.1) (x p.2) 0‖ = 1 := by
      intro p _
      have : A.state (x p.2) 0 = A.state (x p.1) 0 := rfl
      unfold overlap
      rw [this, inner_self_eq_norm_sq_to_K, norm_state]
      simp
    simp only [hW]
    rw [sum_congr rfl this, hN]
    simp
  have final : W T ≤ 17 / 18 * N := by
    have : ∀ p ∈ P, ‖overlap A (x p.1) (x p.2) T‖ ≤ 17 / 18 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨ha, hb⟩ := mem_product.1 hp1
      exact overlap_final A _ _ T _ _ (hf _ ha _ hb hp2) (hA _) (hA _)
    refine le_trans (sum_le_sum this) (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm, hN]
  have total : ∀ t : ℕ, W 0 - W t ≤ t * (2 * N / r) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := step t
      push_cast
      linarith
  have h := total T
  rw [start] at h
  have h2 : N / 18 ≤ T * (2 * N / r) := by linarith
  have h3 : r * N ≤ (36 * T) * N := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 18) rpos.le)
    have e : 18 * r * (T * (2 * N / r)) = (36 * T) * N := by
      field_simp
      ring
    rw [e] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 Npos
  linarith

/-- Theorem 1 without hypotheses. -/
theorem theorem1_unconditional (n : ℕ) (A : Algo (Tri n) Bool) (T : ℕ)
    (hA : A.Computes T (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n)) :
    (n : ℝ) * Real.sqrt n / 2100 ≤ T :=
  theorem1 adversaryBound n A T hA

/-- The lower bound of Corollary 2 without hypotheses. -/
theorem corollary2_lower_unconditional (n : ℕ) (A : Algo (Fin (n + 1) × Fin (n + 1)) Bool) (T : ℕ)
    (hA : A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1)
      (fun G => inL (graph G.1) n)) :
    (n : ℝ) * Real.sqrt n / 2100 ≤ T :=
  corollary2_lower adversaryBound n A T hA

/-! ## One stone -/

theorem oracle_single {I E : Type} [Fintype I] [DecidableEq I] (A : Algo I E) (x : I → Bool) (i : I) :
    A.oracle x (EuclideanSpace.single (some i, false, A.start.2.2) 1) =
      EuclideanSpace.single (some i, x i, A.start.2.2) 1 := by
  refine (LinearIsometryEquiv.piLpCongrLeft_single (p := 2) (𝕜 := ℂ) (Algo.flip x) _ _).trans ?_
  have : Algo.flip x (some i, false, A.start.2.2) = (some i, x i, A.start.2.2) := by
    show (some i, xor false (x i), A.start.2.2) = _
    rw [Bool.false_xor]
  rw [this]

/-- The only move of the game with one stone. -/
def move10 : Tri 1 := ⟨1, ⟨0, by decide⟩⟩

theorem tri_one (p : Tri 1) : p = move10 := by
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := p
  have hj1 : j = 1 := by
    simp only at hi
    omega
  subst hj1
  have hi0 : i = 0 := by
    simp only at hi
    omega
  subst hi0
  rfl

/-- Query the only move and output the answer bit. -/
noncomputable def oneQuery {E : Type} (g : Bool → E) : Algo (Tri 1) E :=
  { W := Unit
    start := (some move10, false, ())
    U := fun _ => LinearIsometryEquiv.refl ℂ _
    out := fun b => g b.2.1 }

theorem oneQuery_state {E : Type} (g : Bool → E) (Γ : Tri 1 → Bool) :
    (oneQuery g).state Γ 1 = EuclideanSpace.single (some move10, Γ move10, ()) 1 := by
  exact oracle_single (oneQuery g) Γ move10

theorem oneQuery_computes {E D : Type} [DecidableEq E] (g : Bool → E) (x : D → Tri 1 → Bool) :
    (oneQuery g).Computes 1 x (fun d => g (x d move10)) := by
  intro d
  unfold Algo.prob
  have hb : (oneQuery g).out (some move10, x d move10, ()) = g (x d move10) := rfl
  refine le_trans ?_ (single_le_sum (fun b _ => ?_)
    (mem_univ (some move10, x d move10, ())))
  · refine le_trans ?_ (le_of_eq (if_pos hb).symm)
    rw [oneQuery_state]
    erw [PiLp.single_apply]
    rw [if_pos rfl, norm_one]
    norm_num
  · split_ifs
    · positivity
    · exact le_rfl

theorem win_one (Γ : Tri 1 → Bool) : win (game Γ) 1 = Γ move10 := by
  apply Bool.eq_iff_iff.2
  rw [win_iff]
  have e : game Γ 1 0 = Γ move10 := by simp [game, move10]
  constructor
  · rintro ⟨i, hi, hg, -⟩
    rw [Nat.lt_one_iff.1 hi, e] at hg
    exact hg
  · intro h
    exact ⟨0, one_pos, by rw [e]; exact h, win_of_none fun i => by simp [game]⟩

theorem winVec_one (Γ : Tri 1 → Bool) : winVec Γ = fun j => decide (j = 1) && Γ move10 := by
  funext j
  unfold winVec
  match j with
  | 0 => exact win_of_none fun i => by simp [game]
  | 1 => simpa using win_one Γ

/-- For one stone, one query computes `Win(Γ)`. -/
theorem computes_one : ∃ (A : Algo (Tri 1) Bool),
    A.Computes 1 (fun Γ : Tri 1 → Bool => Γ) (fun Γ => win (game Γ) 1) := by
  refine ⟨oneQuery id, ?_⟩
  simp only [win_one]
  exact oneQuery_computes id _

/-- The hypothesis of Theorem 3 holds for one stone with `C = 1`. -/
theorem conversion_one : StateConversionAt 1 (fun Γ : Tri 1 → Bool => Γ) winVec := by
  intro K _ u v W hW _
  refine ⟨oneQuery (fun b j => decide (j = 1) && b), 1, by push_cast; linarith, ?_⟩
  have e : (winVec : (Tri 1 → Bool) → _) = fun Γ => (fun b j => decide (j = 1) && b) (Γ move10) :=
    funext winVec_one
  rw [e]
  exact oneQuery_computes _ _

/-- The hypotheses of Theorems 1 and 3 hold together, with a correct algorithm, on the game with one stone. -/
theorem main_instance :
    AdversaryBound ∧ StateConversionAt 1 (fun Γ : Tri 1 → Bool => Γ) winVec ∧
      ∃ (A : Algo (Tri 1) Bool),
        A.Computes 1 (fun Γ : Tri 1 → Bool => Γ) (fun Γ => win (game Γ) 1) :=
  ⟨adversaryBound, conversion_one, computes_one⟩

/-- No algorithm without queries computes `Win(Γ)`, for any number of stones `n ≥ 1`. -/
theorem no_query_fails (n : ℕ) (hn : 1 ≤ n) (A : Algo (Tri n) Bool) :
    ¬ A.Computes 0 (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n) := by
  intro h
  have := theorem1_unconditional n A 0 h
  have h1 : (0 : ℝ) < n * Real.sqrt n / 2100 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  simp only [Nat.cast_zero] at this
  linarith

/-! ## Graphs with two vertices -/

/-- The hypothesis of the upper bound of Corollary 2 holds for graphs on two vertices with `C = 1`, and the only
move of the graph with an edge is read by one query. -/
theorem conversion_graph_one : StateConversionAt 1
    (fun G : {G : Fin (1 + 1) × Fin (1 + 1) → Bool // IsGraph G} => G.1) setVec := by
  intro K _ u v W hW _
  set g : Bool → (Fin 2 → Bool) := fun b j => !(decide (j = 1) && b) with hg
  refine ⟨{ W := Unit
            start := (some (1, 0), false, ())
            U := fun _ => LinearIsometryEquiv.refl ℂ _
            out := fun b => g b.2.1 }, 1, by push_cast; linarith, fun G => ?_⟩
  have e : setVec G = g (G.1 (1, 0)) := by
    funext j
    rw [setVec_eq, winVec_one]
    rfl
  set A : Algo (Fin (1 + 1) × Fin (1 + 1)) (Fin 2 → Bool) :=
    { W := Unit
      start := (some (1, 0), false, ())
      U := fun _ => LinearIsometryEquiv.refl ℂ _
      out := fun b => g b.2.1 } with hA
  have st : A.state G.1 1 = EuclideanSpace.single (some (1, 0), G.1 (1, 0), ()) 1 := by
    exact oracle_single A G.1 (1, 0)
  have hb : A.out (some (1, 0), G.1 (1, 0), ()) = setVec G := e.symm
  unfold Algo.prob
  refine le_trans ?_ (single_le_sum (fun b _ => ?_) (mem_univ (some (1, 0), G.1 (1, 0), ())))
  · refine le_trans ?_ (le_of_eq (if_pos hb).symm)
    rw [st]
    erw [PiLp.single_apply]
    rw [if_pos rfl, norm_one]
    norm_num
  · split_ifs
    · positivity
    · exact le_rfl

end GameLB
