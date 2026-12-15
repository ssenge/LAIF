import TTNSTest.Acc

/-!
# One heavy edge

For a law `q` on a linearly ordered finite alphabet `A`, `Ex q n F` is the expectation of `F` over
words of `n` independent letters with law `q`. Let `τ` be a lower bound for the mass outside any
set of at most `r` letters, `s = ⌈1/τ⌉` and `Qr r = (r + 1)! (e/(e - 1))^r`.

Main results:
* `edge_marginal`: the acceptance at a single edge `k` is the expectation of `shuf r` over words
  with the marginal law of the letter at `k`.
* `Ex_shuf_antitone`: the expectation of `shuf r` does not increase with the length of the word.
* `distinct_runs`: a word of length `1 + m s`, `m ≤ r`, has at least `m + 1` distinct letters with
  probability at least `(1 - (1 - τ)^s)^m`.
* `Ex_blocks`: for a word of `nb` consecutive blocks of length `b`, the expectation of `shuf r` is
  at most the `nb`-th power of the expectation of `1 - [r + 1 distinct letters] / (r + 1)!` on one
  block.
* `heavy_edge_bound`: the expectation of `shuf r` over words of length `N` is at most
  `exp (-⌊N τ / (2r + 1)⌋ / Qr r)`.
* `heavy_edge_one`: it is at most `1/3` once `N τ ≥ (2r + 1)(Qr r log 3 + 1)`.

Content lemmas: `heavy_edge_hyp` (the hypotheses hold for the uniform law on two letters with
`r = 1`, `τ = 1/2`), `heavy_edge_example` (there `54` copies give at most `1/3`) and
`heavy_edge_zero` (with no copies the expectation is `1`, so the condition on `N` is needed).
-/

namespace TTNSTest

open Finset Real
open scoped Nat

variable {A : Type*} [Fintype A] [LinearOrder A]

section Marginal

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The acceptance at a single edge is the expectation of `shuf r` under the marginal law of the
letter at that edge. -/
theorem edge_marginal (p : (K → A) → ℝ) (r N : ℕ) (k : K) :
    AccS p r N {k} =
      ∑ u : Fin N → A, (∏ c, ∑ y ∈ univ.filter (fun y : K → A => y k = u c), p y) * shuf r u := by
  unfold AccS wtN
  simp only [prod_singleton]
  rw [← sum_fiberwise univ (fun x : Fin N → K → A => fun c => x c k)]
  refine sum_congr rfl fun u _ => ?_
  have hfib : univ.filter (fun x : Fin N → K → A => (fun c => x c k) = u) =
      Fintype.piFinset (fun c => univ.filter (fun y : K → A => y k = u c)) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfib, prod_univ_sum, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' : (fun c => x c k) = u :=
    funext fun c => by simpa using Fintype.mem_piFinset.mp hx c
  exact congrArg (fun w => (∏ c, p (x c)) * shuf r w) hx'

end Marginal

/-- Expectation of `F` over words of `n` independent letters with law `q`. -/
noncomputable def Ex (q : A → ℝ) (n : ℕ) (F : (Fin n → A) → ℝ) : ℝ :=
  ∑ w : Fin n → A, (∏ c, q (w c)) * F w

/-- The constant `(r + 1)! (e / (e - 1))^r`. -/
noncomputable def Qr (r : ℕ) : ℝ := (r + 1)! * (exp 1 / (exp 1 - 1)) ^ r

theorem Qr_pos (r : ℕ) : 0 < Qr r := by
  have h : 0 < exp 1 - 1 := by linarith [add_one_le_exp (1 : ℝ)]
  unfold Qr
  exact mul_pos (by positivity) (pow_pos (div_pos (exp_pos 1) h) r)

theorem one_le_Qr (r : ℕ) : 1 ≤ Qr r := by
  have h1 : 0 < exp 1 - 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h2 : 1 ≤ exp 1 / (exp 1 - 1) := by rw [le_div_iff₀ h1]; linarith
  have h3 : (1 : ℝ) ≤ ((r + 1)! : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold Qr
  exact one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ h2)

variable {q : A → ℝ}

lemma sum_wq (hsum : ∑ a, q a = 1) (n : ℕ) : ∑ w : Fin n → A, ∏ c, q (w c) = 1 := by
  have := Fintype.prod_sum (fun (_ : Fin n) (a : A) => q a)
  rw [← this]
  simp [hsum]

lemma Ex_prod (n : ℕ) (g : A → ℝ) :
    Ex q n (fun w => ∏ j, g (w j)) = (∑ a, q a * g a) ^ n := by
  unfold Ex
  have := Fintype.prod_sum (fun (_ : Fin n) (a : A) => q a * g a)
  simp only [prod_const, card_univ, Fintype.card_fin] at this
  rw [this]
  exact sum_congr rfl fun w _ => prod_mul_distrib.symm

lemma Ex_one (hsum : ∑ a, q a = 1) (n : ℕ) : Ex q n (fun _ => 1) = 1 := by
  simp only [Ex, mul_one]
  exact sum_wq hsum n

lemma Ex_mono (hq : ∀ a, 0 ≤ q a) {n : ℕ} {F G : (Fin n → A) → ℝ} (h : ∀ w, F w ≤ G w) :
    Ex q n F ≤ Ex q n G :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (prod_nonneg fun c _ => hq _)

lemma Ex_nonneg (hq : ∀ a, 0 ≤ q a) {n : ℕ} {F : (Fin n → A) → ℝ} (h : ∀ w, 0 ≤ F w) :
    0 ≤ Ex q n F :=
  sum_nonneg fun w _ => mul_nonneg (prod_nonneg fun c _ => hq _) (h w)

lemma Ex_const_sub (hsum : ∑ a, q a = 1) {n : ℕ} (c : ℝ) (F : (Fin n → A) → ℝ) :
    Ex q n (fun w => 1 - c * F w) = 1 - c * Ex q n F := by
  have h1 : Ex q n (fun w => 1 - c * F w) = Ex q n (fun _ => 1) - c * Ex q n F := by
    unfold Ex
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [h1, Ex_one hsum]

/-- Splitting a word into a prefix and a suffix. -/
lemma Ex_append (L1 L2 : ℕ) (F : (Fin (L1 + L2) → A) → ℝ) :
    Ex q (L1 + L2) F = Ex q L1 (fun w1 => Ex q L2 (fun w2 => F (Fin.append w1 w2))) := by
  unfold Ex
  rw [← (Fin.appendEquiv L1 L2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun w1 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w2 _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  exact mul_assoc _ _ _

/-- The expectation of `shuf r` does not increase with the length of the word. -/
theorem Ex_shuf_antitone (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (r : ℕ) {M N : ℕ}
    (h : M ≤ N) : Ex q N (shuf r) ≤ Ex q M (shuf r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Ex_append]
  refine Ex_mono hq fun w1 => ?_
  calc Ex q d (fun w2 => shuf r (Fin.append w1 w2)) ≤ Ex q d (fun _ => shuf r w1) := by
        refine Ex_mono hq fun w2 => ?_
        have := shuf_le_restrict r (Fin.append w1 w2) (Fin.castAdd d) (Fin.castAdd_injective _ _)
        have hc : Fin.append w1 w2 ∘ Fin.castAdd d = w1 := funext fun i => by simp
        rwa [hc] at this
    _ = shuf r w1 := by unfold Ex; rw [← sum_mul, sum_wq hsum, one_mul]

/-- Indicator that a word has at least `m` distinct letters. -/
noncomputable def atLeast (m : ℕ) {n : ℕ} (w : Fin n → A) : ℝ :=
  if m ≤ (univ.image w).card then 1 else 0

lemma atLeast_nonneg (m : ℕ) {n : ℕ} (w : Fin n → A) : 0 ≤ atLeast m w := by
  unfold atLeast; split_ifs <;> norm_num

lemma atLeast_le_one (m : ℕ) {n : ℕ} (w : Fin n → A) : atLeast m w ≤ 1 := by
  unfold atLeast; split_ifs <;> norm_num

lemma image_append_left {L1 L2 : ℕ} (w1 : Fin L1 → A) (w2 : Fin L2 → A) :
    univ.image w1 ⊆ univ.image (Fin.append w1 w2) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨Fin.castAdd L2 i, mem_univ _, by simp⟩

/-- `n` distinct letters give `n` positions with pairwise distinct letters. -/
lemma exists_inj_of_card {n b : ℕ} (w : Fin b → A) (h : n ≤ (univ.image w).card) :
    ∃ G : Fin n → Fin b, Function.Injective (w ∘ G) := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
  choose G hG using fun k => mem_image.mp (hT (T.orderEmbOfFin_mem hc k))
  exact ⟨G, fun k k' hk => (T.orderEmbOfFin hc).injective
    (((hG k).2.symm.trans hk).trans (hG k').2)⟩

/-- A word of length `1 + m s` with `m ≤ r` has at least `m + 1` distinct letters with
probability at least `(1 - (1 - τ)^s)^m`: each run of `s` letters leaves the at most `r` letters
seen so far with probability at least `1 - (1 - τ)^s`. -/
theorem distinct_runs (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {r s : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : ∀ L : Finset A, L.card ≤ r → τ ≤ ∑ a ∈ Lᶜ, q a) :
    ∀ m, m ≤ r → ∀ L, L = 1 + m * s →
      (1 - (1 - τ) ^ s) ^ m ≤ Ex q L (atLeast (m + 1)) := by
  have hp0 : 0 ≤ (1 - τ) ^ s := pow_nonneg (by linarith) s
  have hp1 : (1 - τ) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  intro m
  induction m with
  | zero =>
    intro _ L hL
    subst hL
    haveI : Nonempty (Fin (1 + 0 * s)) := ⟨⟨0, by omega⟩⟩
    have h1 : ∀ w : Fin (1 + 0 * s) → A, atLeast (0 + 1) w = 1 := by
      intro w
      have hne := (univ_nonempty (α := Fin (1 + 0 * s))).image w
      have := hne.card_pos
      unfold atLeast
      rw [if_pos (by omega)]
    rw [pow_zero, show atLeast (0 + 1) = fun _ : Fin (1 + 0 * s) → A => (1 : ℝ) from funext h1,
      Ex_one hsum]
  | succ m ih =>
    intro hm L hL
    obtain rfl : L = (1 + m * s) + s := by rw [hL]; ring
    rw [Ex_append, pow_succ']
    have hstep : ∀ w1 : Fin (1 + m * s) → A,
        (1 - (1 - τ) ^ s) * atLeast (m + 1) w1 ≤
          Ex q s (fun w2 => atLeast (m + 1 + 1) (Fin.append w1 w2)) := by
      intro w1
      by_cases h1 : m + 1 ≤ (univ.image w1).card
      · rw [show atLeast (m + 1) w1 = 1 from if_pos h1, mul_one]
        by_cases h2 : m + 1 + 1 ≤ (univ.image w1).card
        · have hall : ∀ w2 : Fin s → A, atLeast (m + 1 + 1) (Fin.append w1 w2) = 1 :=
            fun w2 => if_pos (h2.trans (card_le_card (image_append_left w1 w2)))
          rw [show (fun w2 : Fin s → A => atLeast (m + 1 + 1) (Fin.append w1 w2)) =
            fun _ => (1 : ℝ) from funext hall, Ex_one hsum]
          linarith
        · have hD : (univ.image w1).card ≤ r := by omega
          have hqD : ∑ a ∈ univ.image w1, q a ≤ 1 - τ := by
            have h3 := hτ _ hD
            have h4 := sum_add_sum_compl (univ.image w1) q
            rw [hsum] at h4
            linarith
          have hpt : ∀ w2 : Fin s → A,
              1 - 1 * ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0) ≤
                atLeast (m + 1 + 1) (Fin.append w1 w2) := by
            intro w2
            by_cases hall : ∀ j, w2 j ∈ univ.image w1
            · have hone : ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0) = 1 :=
                prod_eq_one fun j _ => if_pos (hall j)
              rw [hone]
              have := atLeast_nonneg (m + 1 + 1) (Fin.append w1 w2)
              linarith
            · push_neg at hall
              obtain ⟨j, hj⟩ := hall
              have hsub : insert (w2 j) (univ.image w1) ⊆ univ.image (Fin.append w1 w2) :=
                insert_subset (mem_image.mpr ⟨Fin.natAdd _ j, mem_univ _, by simp⟩)
                  (image_append_left w1 w2)
              have hcard := card_le_card hsub
              rw [card_insert_of_notMem hj] at hcard
              rw [show atLeast (m + 1 + 1) (Fin.append w1 w2) = 1 from if_pos (by omega)]
              have : 0 ≤ ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0) :=
                prod_nonneg fun j _ => by split_ifs <;> norm_num
              linarith
          have hprod : Ex q s (fun w2 => ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0)) =
              (∑ a, q a * (if a ∈ univ.image w1 then (1 : ℝ) else 0)) ^ s :=
            Ex_prod s (fun a => if a ∈ univ.image w1 then (1 : ℝ) else 0)
          have he : ∑ a, q a * (if a ∈ univ.image w1 then (1 : ℝ) else 0) =
              ∑ a ∈ univ.image w1, q a := by
            simp only [mul_ite, mul_one, mul_zero]
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          calc 1 - (1 - τ) ^ s
              ≤ 1 - 1 * Ex q s (fun w2 => ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0)) := by
                rw [hprod, he, one_mul]
                have h0 : 0 ≤ ∑ a ∈ univ.image w1, q a := sum_nonneg fun a _ => hq a
                have := pow_le_pow_left₀ h0 hqD s
                linarith
            _ = Ex q s (fun w2 => 1 - 1 * ∏ j, (if w2 j ∈ univ.image w1 then (1 : ℝ) else 0)) :=
                (Ex_const_sub hsum 1 _).symm
            _ ≤ _ := Ex_mono hq hpt
      · rw [show atLeast (m + 1) w1 = 0 from if_neg h1, mul_zero]
        exact Ex_nonneg hq fun w2 => atLeast_nonneg _ _
    calc (1 - (1 - τ) ^ s) * (1 - (1 - τ) ^ s) ^ m
        ≤ (1 - (1 - τ) ^ s) * Ex q (1 + m * s) (atLeast (m + 1)) :=
          mul_le_mul_of_nonneg_left (ih (by omega) _ rfl) (by linarith)
      _ = Ex q (1 + m * s) (fun w1 => (1 - (1 - τ) ^ s) * atLeast (m + 1) w1) := by
          unfold Ex; rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
      _ ≤ _ := Ex_mono hq hstep

/-- `g` blocks with at least `r + 1` distinct letters each give `shuf r ≤ (1 - 1/(r + 1)!)^g`. -/
lemma shuf_blocks (r : ℕ) {nb b : ℕ} (v : Fin nb → Fin b → A) :
    shuf r (fun c => v (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2) ≤
      ∏ i, (1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) (v i)) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin nb),
      T = univ.filter (fun i => r + 1 ≤ (univ.image (v i)).card) := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ T → r + 1 ≤ (univ.image (v x)).card := by
    intro x hx; rw [hT] at hx; exact (mem_filter.mp hx).2
  have hG : ∀ i : T, ∃ G : Fin (r + 1) → Fin b, Function.Injective (v i ∘ G) := fun i =>
    exists_inj_of_card (v i) (hmem _ i.2)
  choose G hG using hG
  let idx : Fin T.card → T := T.equivFin.symm
  let GG : Fin T.card → Fin (r + 1) → Fin (nb * b) :=
    fun l j => finProdFinEquiv ((idx l : Fin nb), G (idx l) j)
  have hinj : Function.Injective (fun p : Fin T.card × Fin (r + 1) => GG p.1 p.2) := by
    rintro ⟨l, j⟩ ⟨l', j'⟩ h
    simp only [GG, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    have hl : l = l' := T.equivFin.symm.injective (Subtype.ext h.1)
    subst hl
    exact Prod.ext rfl ((hG _).of_comp h.2)
  have hw : ∀ l, Function.Injective
      ((fun c => v (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2) ∘ GG l) := by
    intro l
    have : (fun c => v (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2) ∘ GG l =
        v (idx l) ∘ G (idx l) := by
      funext j; simp only [GG, Function.comp_apply, Equiv.symm_apply_apply]
    rw [this]; exact hG _
  refine (shuf_groups r _ GG hinj hw).trans (le_of_eq ?_)
  rw [show ∏ i, (1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) (v i)) =
      ∏ i, (if r + 1 ≤ (univ.image (v i)).card then 1 - 1 / ((r + 1)! : ℝ) else 1) from
    prod_congr rfl fun i _ => by unfold atLeast; split_ifs <;> ring]
  rw [prod_ite, prod_const_one, mul_one, prod_const, hT]

/-- The expectation of `shuf r` over `nb` independent blocks of length `b`. -/
theorem Ex_blocks (hq : ∀ a, 0 ≤ q a) (r nb b : ℕ) :
    Ex q (nb * b) (shuf r) ≤
      (Ex q b (fun w => 1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) w)) ^ nb := by
  let E : (Fin nb → Fin b → A) ≃ (Fin (nb * b) → A) :=
    (Equiv.curry (Fin nb) (Fin b) A).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))
  have hE : ∀ v c, E v c = v (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 :=
    fun v c => rfl
  have hwt : ∀ v : Fin nb → Fin b → A, ∏ c, q (E v c) = ∏ i, ∏ j, q (v i j) := by
    intro v
    simp only [hE]
    exact (Equiv.prod_comp finProdFinEquiv.symm (fun p : Fin nb × Fin b => q (v p.1 p.2))).trans
      (Fintype.prod_prod_type _)
  unfold Ex
  rw [← E.sum_comp]
  calc ∑ v, (∏ c, q (E v c)) * shuf r (E v)
      ≤ ∑ v : Fin nb → Fin b → A,
          ∏ i, ((∏ j, q (v i j)) * (1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) (v i))) := by
        refine sum_le_sum fun v _ => ?_
        rw [hwt, prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (shuf_blocks r v)
          (prod_nonneg fun i _ => prod_nonneg fun j _ => hq _)
    _ = _ := by
        rw [← Fintype.prod_sum (fun (_ : Fin nb) (w : Fin b → A) =>
          (∏ j, q (w j)) * (1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) w))]
        simp only [prod_const, card_univ, Fintype.card_fin]

/-- One block of length `1 + r s` with `s τ ≥ 1`. -/
lemma block_le (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {r s : ℕ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ L : Finset A, L.card ≤ r → τ ≤ ∑ a ∈ Lᶜ, q a)
    (hsτ : 1 ≤ (s : ℝ) * τ) :
    Ex q (1 + r * s) (fun w => 1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) w) ≤ 1 - 1 / Qr r := by
  have hpow : (1 - τ) ^ s ≤ exp (-1) := by
    calc (1 - τ) ^ s ≤ exp (-τ) ^ s := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg τ) s
      _ = exp (s * -τ) := (Real.exp_nat_mul (-τ) s).symm
      _ ≤ exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he1 : exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hgood : (1 - exp (-1)) ^ r ≤ Ex q (1 + r * s) (atLeast (r + 1)) :=
    le_trans (pow_le_pow_left₀ (by linarith) (by linarith) r)
      (distinct_runs hq hsum hτ0.le hτ1 hτ r le_rfl _ rfl)
  have hconst : 1 / ((r + 1)! : ℝ) * (1 - exp (-1)) ^ r = 1 / Qr r := by
    have hE : exp 1 ≠ 0 := (exp_pos 1).ne'
    have h1 : 1 - exp (-1) = (exp 1 / (exp 1 - 1))⁻¹ := by
      rw [inv_div, exp_neg, eq_div_iff hE, sub_mul, one_mul, inv_mul_cancel₀ hE]
    rw [h1, Qr, inv_pow, one_div, one_div, mul_inv]
  rw [Ex_const_sub hsum]
  have := mul_le_mul_of_nonneg_left hgood (by positivity : (0 : ℝ) ≤ 1 / ((r + 1)! : ℝ))
  linarith

/-- Single heavy edge: for a law `q` whose mass outside any `r` letters is at least `τ`, the
expectation of `shuf r` over `N` independent letters is at most
`exp (-⌊N τ / (2r + 1)⌋ / Qr r)`. -/
theorem heavy_edge_bound (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (r : ℕ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ L : Finset A, L.card ≤ r → τ ≤ ∑ a ∈ Lᶜ, q a)
    (N : ℕ) :
    ∑ u : Fin N → A, (∏ c, q (u c)) * shuf r u ≤
      exp (-(⌊(N : ℝ) * τ / (2 * r + 1)⌋₊ : ℝ) / Qr r) := by
  set s := ⌈1 / τ⌉₊ with hs
  set b := 1 + r * s with hb
  set k := ⌊(N : ℝ) * τ / (2 * r + 1)⌋₊ with hk
  have hb0 : 0 < b := show 0 < 1 + r * s from Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  have hsτ1 : 1 ≤ (s : ℝ) * τ := by
    have := Nat.le_ceil (1 / τ)
    calc (1 : ℝ) = 1 / τ * τ := (one_div_mul_cancel hτ0.ne').symm
      _ ≤ s * τ := mul_le_mul_of_nonneg_right this hτ0.le
  have hsτ2 : (s : ℝ) * τ ≤ 1 + τ := by
    have := Nat.ceil_lt_add_one (one_div_nonneg.mpr hτ0.le)
    calc (s : ℝ) * τ ≤ (1 / τ + 1) * τ := mul_le_mul_of_nonneg_right this.le hτ0.le
      _ = 1 + τ := by rw [add_mul, one_div_mul_cancel hτ0.ne', one_mul]
  have hkb : k ≤ N / b := by
    rw [Nat.le_div_iff_mul_le hb0]
    have hk1 : (k : ℝ) * (2 * r + 1) ≤ N * τ := by
      have := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hτ0.le)
        (by positivity : (0 : ℝ) ≤ 2 * r + 1))
      rwa [le_div_iff₀ (by positivity)] at this
    have hbτ : (b : ℝ) * τ ≤ 2 * r + 1 := by
      rw [hb]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hsτ2 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      have h2 := mul_le_mul_of_nonneg_left hτ1 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      nlinarith
    have : ((k * b : ℕ) : ℝ) * τ ≤ N * τ := by
      push_cast
      calc (k : ℝ) * b * τ = k * (b * τ) := by ring
        _ ≤ k * (2 * r + 1) := mul_le_mul_of_nonneg_left hbτ (Nat.cast_nonneg _)
        _ ≤ N * τ := hk1
    exact_mod_cast le_of_mul_le_mul_right this hτ0
  have hQ := Qr_pos r
  have hQ' : 0 ≤ 1 - 1 / Qr r := by
    have := (div_le_one hQ).mpr (one_le_Qr r)
    linarith
  have hblock0 : 0 ≤ Ex q b (fun w => 1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) w) := by
    refine Ex_nonneg hq fun w => ?_
    have ha1 : 1 / ((r + 1)! : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have := mul_le_mul ha1 (atLeast_le_one (r + 1) w) (atLeast_nonneg _ _) zero_le_one
    linarith
  calc ∑ u : Fin N → A, (∏ c, q (u c)) * shuf r u = Ex q N (shuf r) := rfl
    _ ≤ Ex q (N / b * b) (shuf r) := Ex_shuf_antitone hq hsum r (Nat.div_mul_le_self N b)
    _ ≤ (Ex q b (fun w => 1 - 1 / ((r + 1)! : ℝ) * atLeast (r + 1) w)) ^ (N / b) :=
        Ex_blocks hq r (N / b) b
    _ ≤ (1 - 1 / Qr r) ^ (N / b) :=
        pow_le_pow_left₀ hblock0 (block_le hq hsum hτ0 hτ1 hτ hsτ1) _
    _ ≤ exp (-(1 / Qr r)) ^ (N / b) := pow_le_pow_left₀ hQ' (Real.one_sub_le_exp_neg _) _
    _ = exp (-(((N / b : ℕ) : ℝ) / Qr r)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ exp (-(k : ℝ) / Qr r) := by
        apply Real.exp_le_exp.mpr
        have h1 : (k : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast hkb
        have h2 : (k : ℝ) / Qr r ≤ ((N / b : ℕ) : ℝ) / Qr r :=
          div_le_div_of_nonneg_right h1 hQ.le
        rw [neg_div]
        linarith

/-- Single heavy edge, threshold form: the expectation is at most `1/3` once
`N τ ≥ (2r + 1)(Qr r log 3 + 1)`. -/
theorem heavy_edge_one (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (r : ℕ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ L : Finset A, L.card ≤ r → τ ≤ ∑ a ∈ Lᶜ, q a)
    (N : ℕ) (hN : (2 * r + 1) * (Qr r * log 3 + 1) ≤ (N : ℝ) * τ) :
    ∑ u : Fin N → A, (∏ c, q (u c)) * shuf r u ≤ 1 / 3 := by
  refine (heavy_edge_bound hq hsum r hτ0 hτ1 hτ N).trans ?_
  have hQ := Qr_pos r
  have hr : (0 : ℝ) < 2 * r + 1 := by positivity
  have h1 : Qr r * log 3 + 1 ≤ (N : ℝ) * τ / (2 * r + 1) := by
    rw [le_div_iff₀ hr]
    linarith [mul_comm (Qr r * log 3 + 1) (2 * (r : ℝ) + 1)]
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * τ / (2 * r + 1))
  have h3 : log 3 ≤ (⌊(N : ℝ) * τ / (2 * r + 1)⌋₊ : ℝ) / Qr r := by
    rw [le_div_iff₀ hQ]
    linarith
  calc exp (-(⌊(N : ℝ) * τ / (2 * r + 1)⌋₊ : ℝ) / Qr r) ≤ exp (-log 3) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith
    _ = 1 / 3 := by rw [exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]

/-- Content: the hypotheses hold for the uniform law on two letters with `r = 1`, `τ = 1/2`. -/
theorem heavy_edge_hyp :
    (∀ _a : Fin 2, (0 : ℝ) ≤ 1 / 2) ∧ ∑ _a : Fin 2, (1 / 2 : ℝ) = 1 ∧
      ∀ L : Finset (Fin 2), L.card ≤ 1 → (1 / 2 : ℝ) ≤ ∑ _a ∈ Lᶜ, (1 / 2 : ℝ) := by
  refine ⟨fun _ => by norm_num, by norm_num, fun L hL => ?_⟩
  have h : 1 ≤ Lᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  rw [sum_const, nsmul_eq_mul]
  have : (1 : ℝ) ≤ Lᶜ.card := by exact_mod_cast h
  linarith

/-- Content: for the uniform law on two letters, `r = 1`, `τ = 1/2` and `54` copies the threshold
condition holds, so the expectation is at most `1/3`. -/
theorem heavy_edge_example :
    ∑ u : Fin 54 → Fin 2, (∏ _c : Fin 54, (1 / 2 : ℝ)) * shuf 1 u ≤ 1 / 3 := by
  obtain ⟨h0, h1, h2⟩ := heavy_edge_hyp
  refine heavy_edge_one (q := fun _ => (1 / 2 : ℝ)) (τ := 1 / 2) h0 h1 1 (by norm_num)
    (by norm_num) h2 54 ?_
  have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hQ : Qr 1 ≤ 4 := by
    have he1 : (0 : ℝ) < exp 1 - 1 := by linarith
    have hd : exp 1 / (exp 1 - 1) ≤ 2 := by rw [div_le_iff₀ he1]; linarith
    have hf : (((1 + 1)! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [Qr, hf, pow_one]
    linarith
  have hl : log 3 ≤ 2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hQl : Qr 1 * log 3 ≤ 4 * 2 :=
    mul_le_mul hQ hl (log_nonneg (by norm_num)) (by norm_num)
  push_cast
  linarith

/-- Content: with no copies the expectation is `1`, so `heavy_edge_one` needs its condition on
`N`. -/
theorem heavy_edge_zero (hsum : ∑ a, q a = 1) {r : ℕ} (hr : 0 < r) [Nonempty A] :
    ∑ u : Fin 0 → A, (∏ c, q (u c)) * shuf r u = 1 := by
  have hs : ∀ w : Fin 0 → A, shuf r w = 1 := fun w => by
    obtain ⟨a⟩ := ‹Nonempty A›
    have : w = fun _ => a := funext fun c => c.elim0
    rw [this]; exact shuf_const hr a
  simp only [hs, mul_one]
  exact sum_wq hsum 0

#print axioms edge_marginal
#print axioms heavy_edge_bound
#print axioms heavy_edge_one
#print axioms heavy_edge_example
#print axioms heavy_edge_zero

end TTNSTest
