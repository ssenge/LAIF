import TTNSTest.Acc

/-!
# A good base copy

Edges `K`, alphabet `A`, a law `p` on configurations `K → A`. For sets `Top k` of at most `r`
letters let `tau p Top k` be the probability that the letter at edge `k` lies outside `Top k`, and
for a configuration `x` let `Bx p Top x` be the sum of `tau p Top k` over the edges with
`x k ∉ Top k`. The number `U` is a lower bound on the probability of leaving `S k` at some edge,
for every choice of sets `S k` of at most `r` letters.

* `mean_B`: the mean of `Bx` is `∑ k, tau k ^ 2`.
* `good_prob`: if `∑ k, tau k ^ 2 ≤ U / 4` and `U > 0`, then `Bx ≤ U / 2` with probability at
  least `1 / 2` (Markov's inequality).
* `Ux_ge`: if `Bx p Top x ≤ U / 2`, then for every choice of sets `S k` of at most `r` letters the
  probability of leaving `S k` at some edge of `Gset Top x = {k | x k ∈ Top k}` is at least `U / 2`.
* `base_copy`: with `AccX p r M S x` the acceptance at the edges `S` with the copy `x` in front of
  `M` further copies, if a set of configurations of probability at least `1 / 2` has
  `AccX ≤ β`, then the acceptance with `M + 3` copies is at most `1 / 8 + β`.

Content: `goodProb_hyp_example` (the hypotheses of `good_prob` and `Ux_ge` hold for a law on one
edge with two letters), `AccS_pointMass` (a point mass is accepted with probability `1`) and
`baseCopy_example` (the hypotheses of `base_copy` hold, and the acceptance with `M + 3` copies can
exceed `1 / 8`, so the term `β` cannot be dropped).
-/

namespace TTNSTest

open Finset

variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [LinearOrder A]

/-- Probability that the letter at edge `k` lies outside `Top k`. -/
noncomputable def tau (p : (K → A) → ℝ) (Top : K → Finset A) (k : K) : ℝ :=
  ∑ y with y k ∉ Top k, p y

/-- Sum of `tau k` over the edges where `x` leaves `Top k`. -/
noncomputable def Bx (p : (K → A) → ℝ) (Top : K → Finset A) (x : K → A) : ℝ :=
  ∑ k with x k ∉ Top k, tau p Top k

/-- The edges where `x` lies in `Top k`. -/
def Gset (Top : K → Finset A) (x : K → A) : Finset K := univ.filter fun k => x k ∈ Top k

variable {p : (K → A) → ℝ} {Top : K → Finset A}

theorem tau_nonneg (hp : ∀ y, 0 ≤ p y) (k : K) : 0 ≤ tau p Top k :=
  sum_nonneg fun y _ => hp y

theorem Bx_nonneg (hp : ∀ y, 0 ≤ p y) (x : K → A) : 0 ≤ Bx p Top x :=
  sum_nonneg fun k _ => tau_nonneg hp k

/-- The mean of `Bx` is the sum of the squares of `tau`. -/
theorem mean_B : ∑ x, p x * Bx p Top x = ∑ k, tau p Top k ^ 2 := by
  unfold Bx
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h : ∀ x, p x * (if x k ∉ Top k then tau p Top k else 0) =
      tau p Top k * (if x k ∉ Top k then p x else 0) := fun x => by split_ifs <;> ring
  rw [sum_congr rfl fun x _ => h x, ← mul_sum, ← sum_filter, sq]
  rfl

/-- Markov's inequality for `Bx`. -/
theorem good_prob (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) {U : ℝ} (hU0 : 0 < U)
    (hτ : ∑ k, tau p Top k ^ 2 ≤ U / 4) : 1 / 2 ≤ ∑ x with Bx p Top x ≤ U / 2, p x := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => Bx p Top x ≤ U / 2) p
  rw [hsum] at hsplit
  have hbad : U / 2 * ∑ x with ¬ Bx p Top x ≤ U / 2, p x ≤ U / 4 := by
    rw [mul_sum]
    calc ∑ x with ¬ Bx p Top x ≤ U / 2, U / 2 * p x
        ≤ ∑ x with ¬ Bx p Top x ≤ U / 2, p x * Bx p Top x := by
          refine sum_le_sum fun x hx => ?_
          have := (mem_filter.mp hx).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp this)) (hp x)
      _ ≤ ∑ x, p x * Bx p Top x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => mul_nonneg (hp x) (Bx_nonneg hp x)
      _ ≤ U / 4 := by rw [mean_B]; exact hτ
  have h2 : U / 2 * ∑ x with ¬ Bx p Top x ≤ U / 2, p x ≤ U / 2 * (1 / 2) := by linarith
  have h3 := le_of_mul_le_mul_left h2 (by linarith)
  linarith

/-- If `Bx p Top x ≤ U / 2`, leaving the sets `S k` on the edges of `Gset Top x` alone has
probability at least `U / 2`. -/
theorem Ux_ge (hp : ∀ y, 0 ≤ p y) {r : ℕ} {U : ℝ}
    (hU : ∀ S : K → Finset A, (∀ k, (S k).card ≤ r) → U ≤ ∑ y with ∃ k, y k ∉ S k, p y)
    (hTop : ∀ k, (Top k).card ≤ r) {x : K → A} (hx : Bx p Top x ≤ U / 2)
    (S : K → Finset A) (hS : ∀ k, (S k).card ≤ r) :
    U / 2 ≤ ∑ y with ∃ k ∈ Gset Top x, y k ∉ S k, p y := by
  obtain ⟨S', hS'⟩ : ∃ S' : K → Finset A, ∀ k, S' k = if x k ∈ Top k then S k else Top k :=
    ⟨_, fun _ => rfl⟩
  have hS'c : ∀ k, (S' k).card ≤ r := fun k => by
    rw [hS']; split_ifs; exacts [hS k, hTop k]
  have hnn : ∀ y k, 0 ≤ (if y k ∉ Top k then p y else 0) := fun y k => by
    split_ifs <;> first | exact hp y | exact le_rfl
  have hpt : ∀ y, (if ∃ k, y k ∉ S' k then p y else 0) ≤
      (if ∃ k ∈ Gset Top x, y k ∉ S k then p y else 0) +
        ∑ k with x k ∉ Top k, (if y k ∉ Top k then p y else 0) := by
    intro y
    have hs0 : 0 ≤ ∑ k with x k ∉ Top k, (if y k ∉ Top k then p y else 0) :=
      sum_nonneg fun k _ => hnn y k
    by_cases h : ∃ k, y k ∉ S' k
    · by_cases hG : ∃ k ∈ Gset Top x, y k ∉ S k
      · rw [if_pos h, if_pos hG]; linarith
      · rw [if_pos h, if_neg hG, zero_add]
        obtain ⟨k, hk⟩ := h
        have hxk : x k ∉ Top k := fun hxk =>
          hG ⟨k, mem_filter.mpr ⟨mem_univ _, hxk⟩, by rwa [hS', if_pos hxk] at hk⟩
        have hyk : y k ∉ Top k := by rwa [hS', if_neg hxk] at hk
        have := single_le_sum (f := fun k => if y k ∉ Top k then p y else 0)
          (s := univ.filter fun k => x k ∉ Top k)
          (fun k _ => hnn y k) (mem_filter.mpr ⟨mem_univ k, hxk⟩)
        simp only [hyk, not_false_eq_true, if_true] at this
        exact this
    · rw [if_neg h]
      exact add_nonneg (by split_ifs <;> first | exact hp y | exact le_rfl) hs0
  have key : U ≤ (∑ y with ∃ k ∈ Gset Top x, y k ∉ S k, p y) + Bx p Top x := by
    calc U ≤ ∑ y with ∃ k, y k ∉ S' k, p y := hU S' hS'c
      _ = ∑ y, (if ∃ k, y k ∉ S' k then p y else 0) := sum_filter _ _
      _ ≤ ∑ y, ((if ∃ k ∈ Gset Top x, y k ∉ S k then p y else 0) +
            ∑ k with x k ∉ Top k, (if y k ∉ Top k then p y else 0)) :=
          sum_le_sum fun y _ => hpt y
      _ = (∑ y with ∃ k ∈ Gset Top x, y k ∉ S k, p y) + Bx p Top x := by
          rw [sum_add_distrib]
          congr 1
          · exact (sum_filter _ _).symm
          · rw [sum_comm]
            exact sum_congr rfl fun k _ => (sum_filter _ _).symm
  linarith

/-- Acceptance factor of a tuple of copies at the edges in `S`. -/
noncomputable def accF (r : ℕ) (S : Finset K) {n : ℕ} (w : Fin n → K → A) : ℝ :=
  ∏ k ∈ S, shuf r (fun c => w c k)

/-- Acceptance at the edges in `S` with the copy `x` in front of `M` further copies. -/
noncomputable def AccX (p : (K → A) → ℝ) (r M : ℕ) (S : Finset K) (x : K → A) : ℝ :=
  ∑ t : Fin M → K → A, wtN p t * ∏ k ∈ S, shuf r (fun c => (Fin.cons x t : Fin (M + 1) → K → A) c k)

theorem AccX_eq (r M : ℕ) (S : Finset K) (x : K → A) :
    AccX p r M S x = ∑ t : Fin M → K → A, wtN p t * accF r S (Fin.cons x t : Fin (M + 1) → K → A) :=
  rfl

theorem accF_le_one (r : ℕ) (S : Finset K) {n : ℕ} (w : Fin n → K → A) : accF r S w ≤ 1 :=
  prod_shuf_le_one r S w

theorem AccX_le_one (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r M : ℕ) (S : Finset K)
    (x : K → A) : AccX p r M S x ≤ 1 := by
  rw [AccX_eq]
  calc _ ≤ ∑ t : Fin M → K → A, wtN p t * 1 :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (accF_le_one r S _) (wtN_nonneg hp t)
    _ = 1 := by simp [sum_wtN hsum]

/-- Splitting off the first copy. -/
theorem sum_wtN_cons (n : ℕ) (h : (Fin (n + 1) → K → A) → ℝ) :
    ∑ x : Fin (n + 1) → K → A, wtN p x * h x =
      ∑ a, p a * ∑ t : Fin n → K → A, wtN p t * h (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => K → A).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp [wtN, Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

/-- Keeping one of the first three copies and the last `M` copies does not decrease the
acceptance factor. -/
theorem accF_le_pick (r : ℕ) (S : Finset K) {M : ℕ} (i0 : Fin (M + 3))
    (hi : ∀ j : Fin M, j.succ.succ.succ ≠ i0) (w : Fin (M + 3) → K → A) :
    accF r S w ≤ accF r S (Fin.cons (w i0) (fun j : Fin M => w j.succ.succ.succ) :
      Fin (M + 1) → K → A) := by
  have hinj : Function.Injective
      (Fin.cons i0 (fun j : Fin M => j.succ.succ.succ) : Fin (M + 1) → Fin (M + 3)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, fun a b h => by simpa using h⟩
    rintro ⟨j, hj⟩
    exact hi j hj
  refine prod_le_prod₀ (fun k _ => shuf_nonneg r _) fun k _ => ?_
  refine (shuf_le_restrict r (fun c => w c k) _ hinj).trans_eq (congrArg _ (funext fun j => ?_))
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- Reduction to a good base copy: if the configurations with `AccX ≤ β` have probability at
least `1 / 2`, then the acceptance with `M + 3` copies is at most `1 / 8 + β`. -/
theorem base_copy (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r M : ℕ) (S : Finset K)
    (good : (K → A) → Prop) [DecidablePred good] (hgood : 1 / 2 ≤ ∑ x with good x, p x)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ x, good x → AccX p r M S x ≤ β) :
    AccS p r (M + 3) S ≤ 1 / 8 + β := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (K → A) → (K → A) → (K → A) → ℝ, ∀ a b c, Φ a b c =
      ∑ t : Fin M → K → A, wtN p t * accF r S (Fin.cons a (Fin.cons b
        (Fin.cons c t : Fin (M + 1) → K → A) : Fin (M + 2) → K → A) : Fin (M + 3) → K → A) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hdec : AccS p r (M + 3) S = ∑ a, p a * ∑ b, p b * ∑ c, p c * Φ a b c := by
    refine (sum_wtN_cons (M + 2) (accF r S)).trans
      (sum_congr rfl fun a _ => congrArg (p a * ·) ?_)
    refine (sum_wtN_cons (M + 1) (fun t => accF r S (Fin.cons a t : Fin (M + 3) → K → A))).trans
      (sum_congr rfl fun b _ => congrArg (p b * ·) ?_)
    refine (sum_wtN_cons M (fun t => accF r S (Fin.cons a (Fin.cons b t :
      Fin (M + 2) → K → A) : Fin (M + 3) → K → A))).trans
      (sum_congr rfl fun c _ => congrArg (p c * ·) ?_)
    exact (hΦdef a b c).symm
  have hΦle : ∀ a b c,
      Φ a b c ≤ if good a then β else if good b then β else if good c then β else 1 := by
    intro a b c
    rw [hΦdef]
    split_ifs with ha hb hc
    · refine le_trans ?_ (hβ a ha)
      rw [AccX_eq]
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp t)
      simpa using accF_le_pick r S 0 (fun j => Fin.succ_ne_zero _)
        (Fin.cons a (Fin.cons b (Fin.cons c t : Fin (M + 1) → K → A) : Fin (M + 2) → K → A) :
          Fin (M + 3) → K → A)
    · refine le_trans ?_ (hβ b hb)
      rw [AccX_eq]
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp t)
      simpa using accF_le_pick r S (0 : Fin (M + 2)).succ
        (fun j h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
        (Fin.cons a (Fin.cons b (Fin.cons c t : Fin (M + 1) → K → A) : Fin (M + 2) → K → A) :
          Fin (M + 3) → K → A)
    · refine le_trans ?_ (hβ c hc)
      rw [AccX_eq]
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp t)
      simpa only [Fin.cons_succ, Fin.cons_zero] using accF_le_pick r S (0 : Fin (M + 1)).succ.succ
        (fun j h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h)))
        (Fin.cons a (Fin.cons b (Fin.cons c t : Fin (M + 1) → K → A) : Fin (M + 2) → K → A) :
          Fin (M + 3) → K → A)
    · calc _ ≤ ∑ t : Fin M → K → A, wtN p t * 1 :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (accF_le_one r S _) (wtN_nonneg hp t)
        _ = 1 := by simp [sum_wtN hsum]
  obtain ⟨n, hn⟩ : ∃ n : (K → A) → ℝ, ∀ x, n x = if good x then 0 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ x, p x * n x := ⟨_, rfl⟩
  have hite : ∀ a b c, (if good a then β else if good b then β else if good c then β else 1) ≤
      β + n a * n b * n c := by
    intro a b c
    simp only [hn]
    split_ifs <;> linarith
  have hL : ∀ u : ℝ, ∑ c, p c * (β + u * n c) = β + u * Q := by
    intro u
    calc ∑ c, p c * (β + u * n c) = β * ∑ c, p c + u * ∑ c, p c * n c := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun c _ => by ring
      _ = β + u * Q := by rw [hsum, mul_one, hQ]
  have hQ1 : Q + ∑ x with good x, p x = 1 := by
    rw [hQ, sum_filter, ← sum_add_distrib, ← hsum]
    exact sum_congr rfl fun x _ => by rw [hn]; split_ifs <;> ring
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact sum_nonneg fun x _ => mul_nonneg (hp x) (by rw [hn]; split_ifs <;> norm_num)
  have hQ3 : Q ^ 3 ≤ 1 / 8 :=
    calc Q ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hQ0 (by linarith) 3
      _ = 1 / 8 := by norm_num
  rw [hdec]
  calc ∑ a, p a * ∑ b, p b * ∑ c, p c * Φ a b c
      ≤ ∑ a, p a * ∑ b, p b * ∑ c, p c * (β + n a * n b * n c) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            ((hΦle a b c).trans (hite a b c)) (hp c)) (hp b)) (hp a)
    _ = ∑ a, p a * ∑ b, p b * (β + n a * Q * n b) := by
        refine sum_congr rfl fun a _ => congrArg (p a * ·)
          (sum_congr rfl fun b _ => congrArg (p b * ·) ?_)
        rw [hL]; ring
    _ = ∑ a, p a * (β + Q * Q * n a) := by
        refine sum_congr rfl fun a _ => congrArg (p a * ·) ?_
        rw [hL]; ring
    _ = β + Q ^ 3 := by rw [hL]; ring
    _ ≤ 1 / 8 + β := by linarith

/-! ### Content -/

/-- Sum over the configurations of one edge with two letters. -/
theorem sum_unit_fin2 (f : (Unit → Fin 2) → ℝ) :
    ∑ y, f y = f (fun _ => 0) + f (fun _ => 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)) f (fun a => f (fun _ => a))
    (fun y => congrArg f (funext fun _ => rfl)), Fin.sum_univ_two]

/-- A law on one edge with two letters, of weights `3 / 4` and `1 / 4`. -/
noncomputable def pEx (y : Unit → Fin 2) : ℝ := if y () = 0 then 3 / 4 else 1 / 4

/-- The most likely letter. -/
def TopEx (_ : Unit) : Finset (Fin 2) := {0}

/-- The hypotheses of `good_prob` and `Ux_ge` hold with `r = 1` and `U = 1 / 4`, and the
configuration `0` has `Bx = 0`. -/
theorem goodProb_hyp_example :
    (∀ y, 0 ≤ pEx y) ∧ ∑ y, pEx y = 1 ∧ (∀ k, (TopEx k).card ≤ 1) ∧
    (∀ S : Unit → Finset (Fin 2), (∀ k, (S k).card ≤ 1) →
      (1 / 4 : ℝ) ≤ ∑ y with ∃ k, y k ∉ S k, pEx y) ∧
    (0 : ℝ) < 1 / 4 ∧ ∑ k, tau pEx TopEx k ^ 2 ≤ 1 / 4 / 4 ∧
    Bx pEx TopEx (fun _ => 0) = 0 := by
  refine ⟨fun y => by unfold pEx; split_ifs <;> norm_num, ?_, fun k => by simp [TopEx], ?_,
    by norm_num, ?_, ?_⟩
  · rw [sum_unit_fin2]; norm_num [pEx]
  · intro S hS
    rw [sum_filter, sum_unit_fin2]
    by_cases h0 : (0 : Fin 2) ∈ S ()
    · have h1 : (1 : Fin 2) ∉ S () := fun h1 =>
        absurd (Finset.card_le_one.mp (hS ()) 0 h0 1 h1) (by decide)
      simp [h0, h1, pEx]
    · have hp1 : (0 : ℝ) ≤ if ∃ k : Unit, (fun _ => (1 : Fin 2)) k ∉ S k then pEx (fun _ => 1)
          else 0 := by split_ifs <;> norm_num [pEx]
      simp only [show ∃ k : Unit, (fun _ => (0 : Fin 2)) k ∉ S k from ⟨(), h0⟩, if_true] at hp1 ⊢
      norm_num [pEx] at hp1 ⊢
      linarith
  · have : tau pEx TopEx () = 1 / 4 := by
      unfold tau; rw [sum_filter, sum_unit_fin2]; norm_num [pEx, TopEx]
    simp [this]
    norm_num
  · unfold Bx; simp [TopEx]

/-- A point mass is accepted with probability `1`. -/
theorem AccS_pointMass {r : ℕ} (hr : 0 < r) (y0 : K → A) (N : ℕ) (S : Finset K) :
    AccS (fun y => if y = y0 then 1 else 0) r N S = 1 := by
  unfold AccS
  have hterm : ∀ x : Fin N → K → A, wtN (fun y => if y = y0 then 1 else 0) x *
      ∏ k ∈ S, shuf r (fun c => x c k) = if x = (fun _ => y0) then 1 else 0 := by
    intro x
    by_cases hx : x = fun _ => y0
    · subst hx; simp [wtN, shuf_const hr]
    · obtain ⟨c, hc⟩ : ∃ c, x c ≠ y0 := by
        by_contra h; push_neg at h; exact hx (funext h)
      have hw : wtN (fun y => if y = y0 then 1 else 0) x = 0 :=
        prod_eq_zero (mem_univ c) (by simp [hc])
      simp [hw, hx]
  rw [sum_congr rfl fun x _ => hterm x]
  simp

/-- The hypotheses of `base_copy` hold for the point mass at `0` on one edge with two letters,
with every configuration good and `β = 1`, and there the acceptance with `M + 3` copies is `1`,
above `1 / 8`. -/
theorem baseCopy_example (M : ℕ) :
    let p : (Unit → Fin 2) → ℝ := fun y => if y = (fun _ => 0) then 1 else 0
    (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧ (1 / 2 : ℝ) ≤ ∑ x with True, p x ∧
      (∀ x, True → AccX p 1 M univ x ≤ 1) ∧ (1 / 8 : ℝ) < AccS p 1 (M + 3) univ := by
  intro p
  have hp : ∀ y, 0 ≤ p y := fun y => by simp only [p]; split_ifs <;> norm_num
  have hsum : ∑ y, p y = 1 := by simp [p]
  refine ⟨hp, hsum, by simp [hsum]; norm_num, fun x _ => AccX_le_one hp hsum 1 M univ x, ?_⟩
  rw [show AccS p 1 (M + 3) univ = 1 from AccS_pointMass Nat.one_pos _ _ _]
  norm_num

#print axioms mean_B
#print axioms good_prob
#print axioms Ux_ge
#print axioms base_copy
#print axioms goodProb_hyp_example
#print axioms baseCopy_example

end TTNSTest
