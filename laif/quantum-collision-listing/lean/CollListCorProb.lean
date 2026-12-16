import CollListMain

/-!
# The pair count of a uniformly random function

For `f : Fin N → Fin M` drawn uniformly, `Z f` is the number of colliding pairs (two-element subsets of the
domain on which `f` is constant). The module proves, by counting over all `M ^ N` functions:

* `E Z = C(N,2)/M`, `E Z² = C(N,2)/M + C(N,2) (C(N,2) - 1)/M²`, hence `Var Z ≤ E Z`
  (the pair indicators are pairwise independent);
* the probability that three distinct points have equal values is at most `N³/M²`;
* the probability of three pairwise disjoint colliding pairs, and Markov, second-moment and Chebyshev bounds;
* `good_prob`: with `μ = C(N,2)/M ∈ [K/4, K/2]`, the event "no three points share a value, the number of
  colliding pairs is at least `demand K` and at most `K`" has probability at least `goodMass K μ V` minus the
  probability of a triple, where `V` is the variance of `Z`.
-/

namespace CollListProb

open Finset

variable {N M : ℕ}

/-- Expectation over all functions `Fin N → Fin M` (uniform). -/
noncomputable def ev (g : (Fin N → Fin M) → ℝ) : ℝ := (∑ f, g f) / (M:ℝ)^N

theorem ev_add (g h : (Fin N → Fin M) → ℝ) : ev (fun f => g f + h f) = ev g + ev h := by
  unfold ev; rw [Finset.sum_add_distrib, add_div]

theorem ev_sub (g h : (Fin N → Fin M) → ℝ) : ev (fun f => g f - h f) = ev g - ev h := by
  unfold ev; rw [Finset.sum_sub_distrib, sub_div]

theorem ev_mul_left (c : ℝ) (g : (Fin N → Fin M) → ℝ) : ev (fun f => c * g f) = c * ev g := by
  unfold ev; rw [← Finset.mul_sum, mul_div_assoc]

theorem ev_nonneg {g : (Fin N → Fin M) → ℝ} (h : ∀ f, 0 ≤ g f) : 0 ≤ ev g :=
  div_nonneg (Finset.sum_nonneg fun f _ => h f) (by positivity)

theorem ev_mono {g h : (Fin N → Fin M) → ℝ} (hgh : ∀ f, g f ≤ h f) : ev g ≤ ev h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => hgh f) (by positivity)

theorem ev_const (hM : 0 < M) (c : ℝ) : ev (fun _ : Fin N → Fin M => c) = c := by
  unfold ev
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : (0:ℝ) < (M:ℝ)^N := by positivity
  field_simp

theorem ev_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin N → Fin M) → ℝ) :
    ev (fun f => ∑ i ∈ s, g i f) = ∑ i ∈ s, ev (g i) := by
  unfold ev
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Probability of an event. -/
noncomputable def pr (S : (Fin N → Fin M) → Prop) : ℝ :=
  ev (fun f => @ite ℝ (S f) (Classical.propDecidable _) 1 0)

/-! ## Counting functions with prescribed equalities -/

theorem card_fix (r : Fin N → Fin N) (hr : ∀ x, r (r x) = r x) :
    Fintype.card {f : Fin N → Fin M // ∀ x, f x = f (r x)} =
      M ^ (univ.filter (fun x => r x = x)).card := by
  classical
  have e : {f : Fin N → Fin M // ∀ x, f x = f (r x)} ≃ ({x // r x = x} → Fin M) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g => ⟨fun x => g ⟨r x, hr x⟩, fun x => by
        show g ⟨r x, hr x⟩ = g ⟨r (r x), hr (r x)⟩
        congr 1; exact Subtype.ext (hr x).symm⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        show f.1 (r x) = f.1 x
        exact (f.2 x).symm
      right_inv := fun g => by
        funext y
        show g ⟨r y.1, _⟩ = g y
        congr 1; exact Subtype.ext y.2 }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]

theorem card_moves {s : ℕ} (b t : Fin s → Fin N) (hb : Function.Injective b)
    (ht : ∀ i j, t i ≠ b j) :
    (univ.filter (fun f : Fin N → Fin M => ∀ i, f (b i) = f (t i))).card = M ^ (N - s) := by
  classical
  let r : Fin N → Fin N := fun x => if h : ∃ i, b i = x then t h.choose else x
  have hrb : ∀ i, r (b i) = t i := by
    intro i
    have h : ∃ j, b j = b i := ⟨i, rfl⟩
    simp only [r, h, dite_true]
    rw [hb h.choose_spec]
  have hrn : ∀ x, (¬ ∃ i, b i = x) → r x = x := fun x hx => by simp only [r, hx, dite_false]
  have hrr : ∀ x, r (r x) = r x := by
    intro x
    by_cases h : ∃ i, b i = x
    · obtain ⟨i, rfl⟩ := h
      rw [hrb]
      exact hrn _ (fun ⟨j, hj⟩ => ht i j hj.symm)
    · rw [hrn x h, hrn x h]
  have hset : univ.filter (fun f : Fin N → Fin M => ∀ i, f (b i) = f (t i)) =
      univ.filter (fun f : Fin N → Fin M => ∀ x, f x = f (r x)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h x
      by_cases hx : ∃ i, b i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [hrb]; exact h i
      · rw [hrn x hx]
    · intro h i
      have := h (b i)
      rwa [hrb] at this
  have hfix : univ.filter (fun x => r x = x) = univ \ univ.image b := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists]
    constructor
    · intro hx i hi
      subst hi
      rw [hrb] at hx
      exact ht i i hx
    · intro hx
      exact hrn x (fun ⟨i, hi⟩ => hx i hi)
  rw [hset, ← Fintype.card_subtype, card_fix r hrr, hfix, card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ hb]
  simp

/-- Probability that the equalities `f (b i) = f (t i)` hold. -/
theorem ev_moves (hM : 0 < M) {s : ℕ} (b t : Fin s → Fin N) (hb : Function.Injective b)
    (ht : ∀ i j, t i ≠ b j) :
    ev (fun f : Fin N → Fin M => if ∀ i, f (b i) = f (t i) then (1:ℝ) else 0) = 1 / (M:ℝ)^s := by
  classical
  have hs : s ≤ N := by simpa using Fintype.card_le_of_injective b hb
  unfold ev
  rw [Finset.sum_boole, card_moves b t hb ht]
  have h : (M:ℝ)^N = (M:ℝ)^(N - s) * (M:ℝ)^s := by rw [← pow_add]; congr 1; omega
  rw [h]
  push_cast
  have : (0:ℝ) < (M:ℝ)^s := by positivity
  have : (0:ℝ) < (M:ℝ)^(N-s) := by positivity
  field_simp

theorem ev_congr {g h : (Fin N → Fin M) → ℝ} (hgh : ∀ f, g f = h f) : ev g = ev h := by
  rw [funext hgh]

/-! ## Pairs and the pair count -/

/-- The two-element subsets of the domain. -/
def prs (N : ℕ) : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard 2

theorem card_prs : ((prs N).card : ℝ) = (N.choose 2 : ℝ) := by
  simp [prs, card_powersetCard]

/-- A set on which `f` is constant. -/
def col (f : Fin N → Fin M) (p : Finset (Fin N)) : Prop := ∀ x ∈ p, ∀ y ∈ p, f x = f y

/-- Indicator that `f` is constant on `p`. -/
noncomputable def X (p : Finset (Fin N)) (f : Fin N → Fin M) : ℝ :=
  by classical exact if col f p then 1 else 0

/-- Number of colliding pairs. -/
noncomputable def Zn (f : Fin N → Fin M) : ℕ := by classical exact ((prs N).filter (col f)).card

theorem Zn_eq (f : Fin N → Fin M) : (Zn f : ℝ) = ∑ p ∈ prs N, X p f := by
  classical
  unfold Zn X
  rw [Finset.sum_boole]

theorem col_pair {a b : Fin N} (f : Fin N → Fin M) : col f {a, b} ↔ f a = f b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact h | exact h.symm

theorem X_pair {a b : Fin N} (f : Fin N → Fin M) :
    X {a, b} f = if f a = f b then 1 else 0 := by
  classical
  unfold X
  exact if_congr (col_pair f) rfl rfl

theorem ev_two (hM : 0 < M) (b0 b1 t0 t1 : Fin N) (hb : b0 ≠ b1) (h00 : t0 ≠ b0) (h01 : t0 ≠ b1)
    (h10 : t1 ≠ b0) (h11 : t1 ≠ b1) :
    ev (fun f : Fin N → Fin M => if f b0 = f t0 ∧ f b1 = f t1 then (1:ℝ) else 0) = 1 / (M:ℝ)^2 := by
  classical
  have := ev_moves hM (s := 2) ![b0, b1] ![t0, t1]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hb hij
      · exact hb hij.symm)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp
      · exact h00
      · exact h01
      · exact h10
      · exact h11)
  convert this using 3 with f
  simp [Fin.forall_fin_two]

theorem ev_one (hM : 0 < M) (b0 t0 : Fin N) (h : t0 ≠ b0) :
    ev (fun f : Fin N → Fin M => if f b0 = f t0 then (1:ℝ) else 0) = 1 / (M:ℝ) := by
  classical
  have := ev_moves hM (s := 1) ![b0] ![t0]
    (by intro i j hij; fin_cases i; fin_cases j; rfl)
    (by intro i j; fin_cases i; fin_cases j; simpa using h)
  rw [pow_one] at this
  convert this using 3 with f
  simp

theorem ev_X (hM : 0 < M) {p : Finset (Fin N)} (hp : p ∈ prs N) : ev (X (M := M) p) = 1 / (M:ℝ) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hp).2
  rw [show X (M := M) {a, b} = fun f => if f a = f b then 1 else 0 from funext fun f => X_pair f]
  exact ev_one hM a b hab.symm

theorem ev_XX (hM : 0 < M) {p q : Finset (Fin N)} (hp : p ∈ prs N) (hq : q ∈ prs N) (hpq : p ≠ q) :
    ev (fun f : Fin N → Fin M => X p f * X q f) = 1 / (M:ℝ)^2 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hp).2
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hq).2
  have key : ∀ f : Fin N → Fin M, X (M := M) {a, b} f * X {c, d} f =
      if f a = f b ∧ f c = f d then 1 else 0 := by
    intro f
    rw [X_pair, X_pair]
    by_cases h1 : f a = f b <;> by_cases h2 : f c = f d <;> simp [h1, h2]
  rw [ev_congr key]
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hpq (by rw [h])
    have := ev_two hM b d a a hbd hab (by exact hcd) hab hcd
    rw [← this]; refine ev_congr fun f => ?_
    exact if_congr (by constructor <;> intro h <;> exact ⟨by first | exact h.1 | exact h.1.symm, by first | exact h.2 | exact h.2.symm⟩) rfl rfl
  by_cases had : a = d
  · subst had
    have hbc : b ≠ c := fun h => hpq (by rw [h]; exact Finset.pair_comm _ _)
    have := ev_two hM b c a a hbc hab (by exact hcd.symm) hab hcd.symm
    rw [← this]; refine ev_congr fun f => ?_
    exact if_congr (by constructor <;> intro h <;> exact ⟨by first | exact h.1 | exact h.1.symm, by first | exact h.2 | exact h.2.symm⟩) rfl rfl
  by_cases hbc : b = c
  · subst hbc
    have := ev_two hM a d b b had hab.symm (by exact hcd) hab.symm hcd
    rw [← this]; refine ev_congr fun f => ?_
    exact if_congr (by constructor <;> intro h <;> exact ⟨by first | exact h.1 | exact h.1.symm, by first | exact h.2 | exact h.2.symm⟩) rfl rfl
  by_cases hbd : b = d
  · subst hbd
    have := ev_two hM a c b b hac hab.symm hbc hab.symm hbc
    rw [← this]
  · have := ev_two hM b d a c hbd hab had (fun h => hbc h.symm) hcd
    rw [← this]; refine ev_congr fun f => ?_
    exact if_congr (by constructor <;> intro h <;> exact ⟨by first | exact h.1 | exact h.1.symm, by first | exact h.2 | exact h.2.symm⟩) rfl rfl

/-! ## First and second moments -/

/-- The number of pairs of the domain. -/
noncomputable def pc (N : ℕ) : ℝ := (N.choose 2 : ℝ)

theorem ev_Zn (hM : 0 < M) : ev (fun f : Fin N → Fin M => (Zn f : ℝ)) = pc N / M := by
  rw [funext Zn_eq, ev_sum]
  rw [Finset.sum_congr rfl fun p hp => ev_X hM hp]
  rw [Finset.sum_const, nsmul_eq_mul, card_prs]
  unfold pc; ring

theorem X_mul_self (p : Finset (Fin N)) (f : Fin N → Fin M) : X p f * X p f = X p f := by
  classical
  unfold X; split_ifs <;> simp

theorem ev_XX_sum (hM : 0 < M) {p : Finset (Fin N)} (hp : p ∈ prs N) :
    ∑ q ∈ prs N, ev (fun f : Fin N → Fin M => X p f * X q f) =
      1 / (M:ℝ) + (pc N - 1) / (M:ℝ)^2 := by
  rw [← Finset.add_sum_erase _ _ hp]
  congr 1
  · rw [ev_congr (fun f => X_mul_self p f), ev_X hM hp]
  · rw [Finset.sum_congr rfl fun q hq =>
      ev_XX hM hp (Finset.mem_of_mem_erase hq) (Ne.symm (Finset.ne_of_mem_erase hq))]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp]
    have h1 : 1 ≤ (prs N).card := Finset.card_pos.2 ⟨p, hp⟩
    rw [Nat.cast_sub h1, card_prs]
    unfold pc; push_cast; ring

theorem ev_Zn_sq (hM : 0 < M) :
    ev (fun f : Fin N → Fin M => (Zn f : ℝ)^2) = pc N / M + pc N * (pc N - 1) / (M:ℝ)^2 := by
  have h : ∀ f : Fin N → Fin M, (Zn f : ℝ)^2 = ∑ p ∈ prs N, ∑ q ∈ prs N, X p f * X q f := by
    intro f
    rw [sq, Zn_eq, Finset.sum_mul_sum]
  rw [ev_congr h, ev_sum]
  have : ∀ p ∈ prs N, ev (fun f : Fin N → Fin M => ∑ q ∈ prs N, X p f * X q f) =
      1 / (M:ℝ) + (pc N - 1) / (M:ℝ)^2 := by
    intro p hp
    rw [ev_sum]; exact ev_XX_sum hM hp
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_prs]
  unfold pc
  field_simp

/-- The variance of the number of colliding pairs. -/
noncomputable def Vr (N M : ℕ) : ℝ := ev (fun f : Fin N → Fin M => ((Zn f : ℝ) - pc N / M)^2)

theorem Vr_nonneg : 0 ≤ Vr N M := ev_nonneg fun f => sq_nonneg _

theorem Vr_eq (hM : 0 < M) : Vr N M = pc N / M - pc N / (M:ℝ)^2 := by
  have h : ∀ f : Fin N → Fin M, ((Zn f : ℝ) - pc N / M)^2 =
      (Zn f : ℝ)^2 - (2 * (pc N / M)) * (Zn f : ℝ) + (pc N / M)^2 := by intro f; ring
  unfold Vr
  rw [ev_congr h, ev_add, ev_sub, ev_Zn_sq hM, ev_mul_left, ev_Zn hM, ev_const hM]
  field_simp
  ring

theorem Vr_le (hM : 0 < M) : Vr N M ≤ pc N / M := by
  rw [Vr_eq hM]
  have : 0 ≤ pc N / (M:ℝ)^2 := by unfold pc; positivity
  linarith

/-! ## Events -/

theorem pr_def (S : (Fin N → Fin M) → Prop) [DecidablePred S] :
    pr S = ev (fun f => if S f then (1:ℝ) else 0) := by
  unfold pr; exact ev_congr fun f => by by_cases h : S f <;> simp [h]

theorem pr_nonneg (S : (Fin N → Fin M) → Prop) : 0 ≤ pr S := by
  classical
  rw [pr_def]; exact ev_nonneg fun f => by split_ifs <;> norm_num

theorem pr_mono {S S' : (Fin N → Fin M) → Prop} (h : ∀ f, S f → S' f) : pr S ≤ pr S' := by
  classical
  rw [pr_def, pr_def]
  exact ev_mono fun f => by
    by_cases hS : S f
    · simp [hS, h f hS]
    · simp only [hS, ite_false]; split_ifs <;> norm_num

theorem pr_compl (hM : 0 < M) (S : (Fin N → Fin M) → Prop) : pr (fun f => ¬ S f) = 1 - pr S := by
  classical
  rw [pr_def, pr_def]
  have h1 := ev_const (N := N) hM (1:ℝ)
  have h2 := ev_sub (fun _ : Fin N → Fin M => (1:ℝ)) (fun f => if S f then (1:ℝ) else 0)
  rw [h1] at h2
  rw [← h2]
  exact ev_congr fun f => by by_cases h : S f <;> simp [h]

theorem pr_union3 {A B C : (Fin N → Fin M) → Prop} :
    pr (fun f => A f ∨ B f ∨ C f) ≤ pr A + pr B + pr C := by
  classical
  rw [pr_def, pr_def, pr_def, pr_def, ← ev_add, ← ev_add]
  exact ev_mono fun f => by
    by_cases ha : A f <;> by_cases hb : B f <;> by_cases hc : C f <;> simp [ha, hb, hc]

theorem pr_le_ev {S : (Fin N → Fin M) → Prop} {g : (Fin N → Fin M) → ℝ} {c : ℝ} (hM : 0 < M)
    (hc : 0 < c) (hg : ∀ f, 0 ≤ g f) (h : ∀ f, S f → c ≤ g f) : pr S ≤ ev g / c := by
  classical
  rw [le_div_iff₀ hc, pr_def, mul_comm, ← ev_mul_left]
  exact ev_mono fun f => by
    by_cases hS : S f
    · simp [hS, h f hS]
    · simp [hS, hg f]

/-! ### Markov, second moment and Chebyshev -/

theorem pr_markov (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    pr (fun f : Fin N → Fin M => t ≤ (Zn f : ℝ)) ≤ pc N / M / t := by
  rw [← ev_Zn hM]
  exact pr_le_ev hM ht (fun f => Nat.cast_nonneg _) fun f h => h

theorem pr_two (hM : 0 < M) :
    pr (fun f : Fin N → Fin M => 2 ≤ Zn f) ≤ (pc N / M)^2 / 2 := by
  have h := pr_le_ev (S := fun f : Fin N → Fin M => 2 ≤ Zn f)
    (g := fun f => (Zn f : ℝ)^2 - Zn f) (c := 2) hM (by norm_num)
    (fun f => by
      have : (Zn f : ℝ) ≤ (Zn f : ℝ)^2 := by
        rcases Nat.eq_zero_or_pos (Zn f) with h | h
        · simp [h]
        · have : (1:ℝ) ≤ Zn f := by exact_mod_cast h
          nlinarith
      linarith)
    (fun f hf => by
      have : (2:ℝ) ≤ Zn f := by exact_mod_cast hf
      nlinarith)
  refine h.trans ?_
  rw [ev_sub, ev_Zn_sq hM, ev_Zn hM]
  have hp : 0 ≤ pc N := by unfold pc; positivity
  have : pc N / M + pc N * (pc N - 1) / (M:ℝ)^2 - pc N / M ≤ (pc N / M)^2 := by
    have : pc N * (pc N - 1) / (M:ℝ)^2 ≤ pc N * pc N / (M:ℝ)^2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [div_pow]; linarith [show pc N * pc N / (M:ℝ)^2 = pc N^2 / (M:ℝ)^2 by ring]
  exact div_le_div_of_nonneg_right this (by norm_num)

theorem pr_cheb_low (hM : 0 < M) (hμ : 0 < pc N / M) :
    pr (fun f : Fin N → Fin M => (Zn f : ℝ) < pc N / M / 2) ≤ 4 * Vr N M / (pc N / M)^2 := by
  have h := pr_le_ev (S := fun f : Fin N → Fin M => (Zn f : ℝ) < pc N / M / 2)
    (g := fun f => ((Zn f : ℝ) - pc N / M)^2) (c := (pc N / M)^2 / 4) hM (by positivity)
    (fun f => sq_nonneg _)
    (fun f hf => by nlinarith)
  refine h.trans (le_of_eq ?_)
  unfold Vr; rw [div_div_eq_mul_div]; ring

theorem pr_cheb_high (hM : 0 < M) {K : ℝ} (hK : pc N / M < K) :
    pr (fun f : Fin N → Fin M => K < (Zn f : ℝ)) ≤ Vr N M / (K - pc N / M)^2 := by
  have hpos : 0 < K - pc N / M := by linarith
  have h := pr_le_ev (S := fun f : Fin N → Fin M => K < (Zn f : ℝ))
    (g := fun f => ((Zn f : ℝ) - pc N / M)^2) (c := (K - pc N / M)^2) hM (by positivity)
    (fun f => sq_nonneg _)
    (fun f hf => by nlinarith)
  exact h

/-- Second moment: the probability of at least one pair is at least `μ / (1 + μ)`. -/
theorem pr_one (hM : 0 < M) (hμ : 0 < pc N / M) :
    pc N / M / (1 + pc N / M) ≤ pr (fun f : Fin N → Fin M => 1 ≤ Zn f) := by
  classical
  set μ := pc N / (M:ℝ) with hμdef
  have hpow : (0:ℝ) < (M:ℝ)^N := by positivity
  -- Cauchy-Schwarz: (E Z)^2 ≤ E Z^2 * P(Z ≥ 1)
  have hcs : (∑ f : Fin N → Fin M, (Zn f : ℝ))^2 ≤
      (∑ f : Fin N → Fin M, (Zn f : ℝ)^2) * ∑ f : Fin N → Fin M, (if 1 ≤ Zn f then (1:ℝ) else 0) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N → Fin M))
      (fun f => (Zn f : ℝ)) (fun f => if 1 ≤ Zn f then (1:ℝ) else 0)
    have e1 : ∀ f : Fin N → Fin M, (Zn f : ℝ) * (if 1 ≤ Zn f then (1:ℝ) else 0) = Zn f := by
      intro f
      by_cases h1 : 1 ≤ Zn f
      · simp [h1]
      · have : Zn f = 0 := by omega
        simp [this]
    have e2 : ∀ f : Fin N → Fin M, (if 1 ≤ Zn f then (1:ℝ) else 0)^2 = if 1 ≤ Zn f then 1 else 0 := by
      intro f; split_ifs <;> norm_num
    simpa only [e1, e2] using h
  have hE1 : (∑ f : Fin N → Fin M, (Zn f : ℝ)) = μ * (M:ℝ)^N := by
    have := ev_Zn (N := N) hM
    unfold ev at this
    rw [div_eq_iff hpow.ne'] at this
    exact this
  have hE2 : (∑ f : Fin N → Fin M, (Zn f : ℝ)^2) ≤ (μ + μ^2) * (M:ℝ)^N := by
    have := ev_Zn_sq (N := N) hM
    unfold ev at this
    rw [div_eq_iff hpow.ne'] at this
    rw [this]
    have hp : 0 ≤ pc N := by unfold pc; positivity
    have : pc N / M + pc N * (pc N - 1) / (M:ℝ)^2 ≤ μ + μ^2 := by
      rw [hμdef, div_pow]
      have : pc N * (pc N - 1) / (M:ℝ)^2 ≤ pc N^2 / (M:ℝ)^2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right this hpow.le
  have hq : pr (fun f : Fin N → Fin M => 1 ≤ Zn f) =
      (∑ f : Fin N → Fin M, (if 1 ≤ Zn f then (1:ℝ) else 0)) / (M:ℝ)^N := by
    rw [pr_def]; rfl
  rw [hq, le_div_iff₀ hpow]
  set Q := ∑ f : Fin N → Fin M, (if 1 ≤ Zn f then (1:ℝ) else 0) with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun f _ => by split_ifs <;> norm_num
  rw [hE1] at hcs
  have h3 : (μ * (M:ℝ)^N)^2 ≤ (μ + μ^2) * (M:ℝ)^N * Q :=
    hcs.trans (mul_le_mul_of_nonneg_right hE2 hQ0)
  have h4 : μ^2 * (M:ℝ)^N * (M:ℝ)^N ≤ (μ + μ^2) * Q * (M:ℝ)^N := by nlinarith
  have h5 : μ^2 * (M:ℝ)^N ≤ (μ + μ^2) * Q := le_of_mul_le_mul_right h4 hpow
  have h6 : μ * (M:ℝ)^N ≤ (1 + μ) * Q := by
    have : μ * (μ * (M:ℝ)^N) ≤ μ * ((1 + μ) * Q) := by nlinarith
    exact le_of_mul_le_mul_left this hμ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

/-! ### Three points with equal values -/

/-- Three distinct points of the domain have the same value. -/
def Tr (f : Fin N → Fin M) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ f a = f b ∧ f b = f c

theorem pr_Tr_le (hM : 0 < M) : pr (Tr (N := N) (M := M)) ≤ (N:ℝ)^3 / (M:ℝ)^2 := by
  classical
  rw [pr_def]
  let term : Fin N × Fin N × Fin N → (Fin N → Fin M) → ℝ := fun x f =>
    if x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2 ∧ f x.1 = f x.2.1 ∧ f x.2.1 = f x.2.2 then 1 else 0
  have h1 : ev (fun f : Fin N → Fin M => if Tr f then (1:ℝ) else 0) ≤
      ev (fun f => ∑ x : Fin N × Fin N × Fin N, term x f) := by
    refine ev_mono fun f => ?_
    by_cases h : Tr f
    · obtain ⟨a, b, c, hab, hbc, hac, h1, h2⟩ := h
      rw [if_pos ⟨a, b, c, hab, hbc, hac, h1, h2⟩]
      have : term (a, b, c) f = 1 := by simp [term, hab, hbc, hac, h1, h2]
      calc (1:ℝ) = term (a, b, c) f := this.symm
        _ ≤ _ := Finset.single_le_sum (f := fun x => term x f)
          (fun x _ => by simp only [term]; split_ifs <;> norm_num) (Finset.mem_univ _)
    · rw [if_neg h]
      exact Finset.sum_nonneg fun x _ => by simp only [term]; split_ifs <;> norm_num
  rw [ev_sum] at h1
  refine h1.trans ?_
  have h2 : ∀ x : Fin N × Fin N × Fin N, ev (term x) ≤ 1 / (M:ℝ)^2 := by
    intro x
    obtain ⟨a, b, c⟩ := x
    by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · obtain ⟨hab, hbc, hac⟩ := hd
      have := ev_two hM a c b b hac hab.symm hbc hab.symm hbc
      refine le_of_eq (Eq.trans (ev_congr fun f => ?_) this)
      simp only [term, hab, hbc, hac, true_and, ne_eq, not_false_eq_true]
      exact if_congr (by constructor <;> intro h <;> exact ⟨h.1, by first | exact h.2.symm | exact h.2⟩) rfl rfl
    · have : term (a, b, c) = fun _ => 0 := by
        funext f; simp only [term]; rw [if_neg]; tauto
      rw [this, ev_const hM]; positivity
  calc ∑ x : Fin N × Fin N × Fin N, ev (term x) ≤ ∑ x : Fin N × Fin N × Fin N, 1 / (M:ℝ)^2 :=
        Finset.sum_le_sum fun x _ => h2 x
    _ = (N:ℝ)^3 / (M:ℝ)^2 := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### Three disjoint colliding pairs -/

theorem disjoint_of_not_Tr {f : Fin N → Fin M} (hT : ¬ Tr f) {p q : Finset (Fin N)} (hp : p ∈ prs N)
    (hq : q ∈ prs N) (hcp : col f p) (hcq : col f q) (hpq : p ≠ q) : Disjoint p q := by
  classical
  rw [Finset.disjoint_left]
  intro x hxp hxq
  have hp2 : p.card = 2 := (mem_powersetCard.1 hp).2
  have hq2 : q.card = 2 := (mem_powersetCard.1 hq).2
  obtain ⟨y, hyp, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < p.card) x
  obtain ⟨z, hzq, hzx⟩ := Finset.exists_mem_ne (by omega : 1 < q.card) x
  have hpe : p = {x, y} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    · rw [hp2, Finset.card_pair (Ne.symm hyx)]
  have hqe : q = {x, z} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    · rw [hq2, Finset.card_pair (Ne.symm hzx)]
  have hyz : y ≠ z := by
    intro h; apply hpq; rw [hpe, hqe, h]
  apply hT
  exact ⟨y, x, z, hyx, Ne.symm hzx, hyz, hcp y hyp x hxp, hcq x hxq z hzq⟩

/-- The sum over three-element families of pairwise disjoint pairs of the product of indicators. -/
noncomputable def G3 (f : Fin N → Fin M) : ℝ :=
  ∑ S ∈ (prs N).powersetCard 3,
    @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q) (Classical.propDecidable _) (∏ p ∈ S, X p f) 0

theorem ev_prod3 (hM : 0 < M) {S : Finset (Finset (Fin N))} (hS : S ∈ (prs N).powersetCard 3)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q) :
    ev (fun f : Fin N → Fin M => ∏ p ∈ S, X p f) = 1 / (M:ℝ)^3 := by
  classical
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hS
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 hcard
  have hp : p ∈ prs N := hsub (by simp)
  have hq : q ∈ prs N := hsub (by simp)
  have hr : r ∈ prs N := hsub (by simp)
  obtain ⟨a1, b1, hab1, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hp).2
  obtain ⟨a2, b2, hab2, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hq).2
  obtain ⟨a3, b3, hab3, rfl⟩ := Finset.card_eq_two.1 (mem_powersetCard.1 hr).2
  have d12 := hd _ (by simp) _ (by simp) hpq
  have d13 := hd _ (by simp) _ (by simp) hpr
  have d23 := hd _ (by simp) _ (by simp) hqr
  rw [Finset.disjoint_left] at d12 d13 d23
  have e11 := d12 (a := a1) (by simp); have e12 := d12 (a := b1) (by simp)
  have e21 := d13 (a := a1) (by simp); have e22 := d13 (a := b1) (by simp)
  have e31 := d23 (a := a2) (by simp); have e32 := d23 (a := b2) (by simp)
  simp only [mem_insert, mem_singleton, not_or] at e11 e12 e21 e22 e31 e32
  have hprod : ∀ f : Fin N → Fin M, ∏ x ∈ ({{a1, b1}, {a2, b2}, {a3, b3}} : Finset (Finset (Fin N))), X x f
      = if (f b1 = f a1 ∧ f b2 = f a2 ∧ f b3 = f a3) then 1 else 0 := by
    intro f
    rw [Finset.prod_insert (by simpa using ⟨hpq, hpr⟩), Finset.prod_pair hqr, X_pair, X_pair, X_pair]
    by_cases h1 : f a1 = f b1 <;> by_cases h2 : f a2 = f b2 <;> by_cases h3 : f a3 = f b3 <;>
      simp [h1, h2, h3, eq_comm]
  rw [ev_congr hprod]
  have := ev_moves hM (s := 3) ![b1, b2, b3] ![a1, a2, a3]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact absurd hij e12.2
        | exact absurd hij.symm e12.2
        | exact absurd hij e22.2
        | exact absurd hij.symm e22.2
        | exact absurd hij e32.2
        | exact absurd hij.symm e32.2)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp
      all_goals first
        | exact hab1
        | exact hab2
        | exact hab3
        | exact e11.2
        | exact e21.2
        | exact e31.2
        | exact fun h => e12.1 h.symm
        | exact fun h => e22.1 h.symm
        | exact fun h => e32.1 h.symm)
  rw [← this]
  exact ev_congr fun f => if_congr (by simp [Fin.forall_fin_succ, and_assoc]) rfl rfl

theorem X_nonneg (p : Finset (Fin N)) (f : Fin N → Fin M) : 0 ≤ X p f := by
  classical
  unfold X; split_ifs <;> norm_num

theorem X_eq_one {p : Finset (Fin N)} {f : Fin N → Fin M} (h : col f p) : X p f = 1 := by
  classical
  unfold X; rw [if_pos h]

theorem G3_nonneg (f : Fin N → Fin M) : 0 ≤ G3 f := by
  classical
  unfold G3
  refine Finset.sum_nonneg fun S _ => ?_
  by_cases h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q
  · rw [if_pos h]
    exact Finset.prod_nonneg fun p _ => X_nonneg p f
  · rw [if_neg h]

theorem one_le_G3 {f : Fin N → Fin M} (h3 : 3 ≤ Zn f) (hT : ¬ Tr f) : 1 ≤ G3 f := by
  classical
  have hc : 3 ≤ ((prs N).filter (col f)).card := h3
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
  have hSprs : S ⊆ prs N := hSsub.trans (Finset.filter_subset _ _)
  have hmem : S ∈ (prs N).powersetCard 3 := mem_powersetCard.2 ⟨hSprs, hScard⟩
  have hcol : ∀ p ∈ S, col f p := fun p hp => (Finset.mem_filter.1 (hSsub hp)).2
  have hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q := fun p hp q hq hpq =>
    disjoint_of_not_Tr hT (hSprs hp) (hSprs hq) (hcol p hp) (hcol q hq) hpq
  have hone : (∏ p ∈ S, X p f) = 1 := Finset.prod_eq_one fun p hp => X_eq_one (hcol p hp)
  unfold G3
  calc (1:ℝ) = @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q) (Classical.propDecidable _)
        (∏ p ∈ S, X p f) 0 := by rw [if_pos hd, hone]
    _ ≤ _ := Finset.single_le_sum (f := fun S => @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q)
        (Classical.propDecidable _) (∏ p ∈ S, X p f) 0)
        (fun S _ => by
          by_cases h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q
          · rw [if_pos h]; exact Finset.prod_nonneg fun p _ => X_nonneg p f
          · rw [if_neg h]) hmem

theorem ev_G3_le (hM : 0 < M) : ev (G3 (N := N) (M := M)) ≤ (pc N / M)^3 / 6 := by
  classical
  have h1 : ev (G3 (N := N) (M := M)) = ∑ S ∈ (prs N).powersetCard 3,
      ev (fun f : Fin N → Fin M => @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q)
        (Classical.propDecidable _) (∏ p ∈ S, X p f) 0) := by
    unfold G3; exact ev_sum _ _
  rw [h1]
  have h2 : ∀ S ∈ (prs N).powersetCard 3, ev (fun f : Fin N → Fin M =>
      @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q) (Classical.propDecidable _) (∏ p ∈ S, X p f) 0)
      ≤ 1 / (M:ℝ)^3 := by
    intro S hS
    by_cases hd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q
    · rw [ev_congr (g := fun f : Fin N → Fin M => @ite ℝ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p q)
        (Classical.propDecidable _) (∏ p ∈ S, X p f) 0) (h := fun f => ∏ p ∈ S, X p f)
        (fun f => by rw [if_pos hd]), ev_prod3 hM hS hd]
    · rw [ev_congr (h := fun _ => (0:ℝ)) (fun f => by rw [if_neg hd]), ev_const hM]
      positivity
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hch' : (((prs N).card.choose 3 : ℕ) : ℝ) ≤ pc N ^ 3 / 6 := by
    have := Nat.choose_le_pow_div (α := ℝ) 3 (prs N).card
    simp only [Nat.factorial] at this
    rw [card_prs] at this
    unfold pc; norm_num at this ⊢; linarith
  calc (((prs N).card.choose 3 : ℕ) : ℝ) * (1 / (M:ℝ)^3) ≤ pc N ^ 3 / 6 * (1 / (M:ℝ)^3) :=
        mul_le_mul_of_nonneg_right hch' (by positivity)
    _ = (pc N / M)^3 / 6 := by rw [div_pow]; ring

theorem pr_three (hM : 0 < M) :
    pr (fun f : Fin N → Fin M => 3 ≤ Zn f ∧ ¬ Tr f) ≤ (pc N / M)^3 / 6 := by
  have h := pr_le_ev (S := fun f : Fin N → Fin M => 3 ≤ Zn f ∧ ¬ Tr f) (g := G3) (c := 1) hM
    one_pos G3_nonneg (fun f hf => one_le_G3 hf.1 hf.2)
  rw [div_one] at h
  exact h.trans (ev_G3_le hM)

/-! ### The good event -/

/-- At least one pair collides with probability at least `K/(K+4)` when `μ ≥ K/4`. -/
theorem pr_one_K (hM : 0 < M) {K : ℕ} (hK : 1 ≤ K) (hμ1 : (K:ℝ)/4 ≤ pc N / M) :
    (K:ℝ) / (K + 4) ≤ pr (fun f : Fin N → Fin M => 1 ≤ Zn f) := by
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hμ : 0 < pc N / (M:ℝ) := by linarith
  refine le_trans ?_ (pr_one hM hμ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The event that no three points share a value and the number of colliding pairs lies in
`[demand K, K]`. -/
def Good (K : ℕ) (f : Fin N → Fin M) : Prop :=
  ¬ Tr f ∧ CollListMain.demand K ≤ Zn f ∧ Zn f ≤ K

theorem good_prob (hM : 0 < M) {K : ℕ} (hK : 1 ≤ K) (hμ1 : (K:ℝ)/4 ≤ pc N / M)
    (hμ2 : pc N / M ≤ (K:ℝ)/2) :
    CollListMain.goodMass K (pc N / M) (Vr N M) ≤
      pr (Good (N := N) (M := M) K) + pr (Tr (N := N) (M := M)) := by
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hμ : 0 < pc N / (M:ℝ) := by linarith
  have hc := pr_compl hM (Good (N := N) (M := M) K)
  have hone := pr_one_K (N := N) hM hK hμ1
  have hnot1 := pr_compl hM (fun f : Fin N → Fin M => 1 ≤ Zn f)
  have hT0 := pr_nonneg (Tr (N := N) (M := M))
  unfold CollListMain.goodMass
  by_cases h64 : 64 ≤ K
  · rw [if_pos h64]
    have hK64 : (64:ℝ) ≤ K := by exact_mod_cast h64
    have hsub : pr (fun f : Fin N → Fin M => ¬ Good K f) ≤
        pr (fun f : Fin N → Fin M => Tr f ∨ (Zn f : ℝ) < pc N / M / 2 ∨ (K:ℝ) < Zn f) := by
      refine pr_mono fun f hf => ?_
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      apply hf
      refine ⟨h1, ?_, by exact_mod_cast h3⟩
      unfold CollListMain.demand
      rw [if_pos h64, Nat.ceil_le]
      linarith
    have hu := pr_union3 (A := Tr (N := N) (M := M))
      (B := fun f : Fin N → Fin M => (Zn f : ℝ) < pc N / M / 2)
      (C := fun f : Fin N → Fin M => (K:ℝ) < Zn f)
    have hlo := pr_cheb_low (N := N) hM hμ
    have hhi := pr_cheb_high (N := N) hM (K := K) (by linarith)
    linarith
  · rw [if_neg h64]
    have hd : CollListMain.demand K = 1 := by unfold CollListMain.demand; rw [if_neg h64]
    by_cases hK1 : K = 1
    · subst hK1
      rw [if_pos rfl]
      have hsub : pr (fun f : Fin N → Fin M => ¬ Good 1 f) ≤
          pr (fun f : Fin N → Fin M => Tr f ∨ ¬ (1 ≤ Zn f) ∨ 2 ≤ Zn f) := by
        refine pr_mono fun f hf => ?_
        by_contra hcon
        push_neg at hcon
        obtain ⟨h1, h2, h3⟩ := hcon
        exact hf ⟨h1, by rw [hd]; exact h2, by omega⟩
      have hu := pr_union3 (A := Tr (N := N) (M := M))
        (B := fun f : Fin N → Fin M => ¬ (1 ≤ Zn f)) (C := fun f : Fin N → Fin M => 2 ≤ Zn f)
      have h2 := pr_two (N := N) hM
      simp only [Nat.cast_one] at hμ1 hμ2 hone
      have : (pc N / (M:ℝ))^2 / 2 ≤ 1/8 := by nlinarith
      norm_num at hone
      linarith
    · by_cases hK2 : K = 2
      · subst hK2
        rw [if_neg (by omega), if_pos rfl]
        have hsub : pr (fun f : Fin N → Fin M => ¬ Good 2 f) ≤
            pr (fun f : Fin N → Fin M => Tr f ∨ ¬ (1 ≤ Zn f) ∨ (3 ≤ Zn f ∧ ¬ Tr f)) := by
          refine pr_mono fun f hf => ?_
          by_contra hcon
          push_neg at hcon
          obtain ⟨h1, h2, h3⟩ := hcon
          exact hf ⟨h1, by rw [hd]; exact h2, by
            by_contra hlt; exact h1 (h3 (by omega))⟩
        have hu := pr_union3 (A := Tr (N := N) (M := M))
          (B := fun f : Fin N → Fin M => ¬ (1 ≤ Zn f))
          (C := fun f : Fin N → Fin M => 3 ≤ Zn f ∧ ¬ Tr f)
        have h3 := pr_three (N := N) hM
        simp only [Nat.cast_ofNat] at hμ1 hμ2 hone
        have : (pc N / (M:ℝ))^3 / 6 ≤ 1/6 := by
          have : (pc N / (M:ℝ))^3 ≤ 1 := by
            have h0 : 0 ≤ pc N / (M:ℝ) := hμ.le
            calc (pc N / (M:ℝ))^3 ≤ 1^3 := pow_le_pow_left₀ h0 (by linarith) 3
              _ = 1 := one_pow 3
          linarith
        norm_num at hone
        linarith
      · rw [if_neg hK1, if_neg hK2]
        have hsub : pr (fun f : Fin N → Fin M => ¬ Good K f) ≤
            pr (fun f : Fin N → Fin M => Tr f ∨ ¬ (1 ≤ Zn f) ∨ (K:ℝ) + 1 ≤ Zn f) := by
          refine pr_mono fun f hf => ?_
          by_contra hcon
          push_neg at hcon
          obtain ⟨h1, h2, h3⟩ := hcon
          refine hf ⟨h1, by rw [hd]; exact h2, ?_⟩
          have : (Zn f : ℝ) < K + 1 := h3
          have : Zn f < K + 1 := by exact_mod_cast this
          omega
        have hu := pr_union3 (A := Tr (N := N) (M := M))
          (B := fun f : Fin N → Fin M => ¬ (1 ≤ Zn f))
          (C := fun f : Fin N → Fin M => (K:ℝ) + 1 ≤ Zn f)
        have hmk := pr_markov (N := N) hM (t := (K:ℝ) + 1) (by linarith)
        have : pc N / M / ((K:ℝ) + 1) ≤ (K:ℝ) / (2 * K + 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        linarith

end CollListProb
