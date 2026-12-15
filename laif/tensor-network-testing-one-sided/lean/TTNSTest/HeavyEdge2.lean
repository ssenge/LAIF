import TTNSTest.HeavyEdge
import TTNSTest.Poisson
import TTNSTest.WellCond
import TTNSTest.ChainEdge
import TTNSTest.RSKCount

/-!
# One heavy edge: the second threshold

Let `q` be a law on a linearly ordered finite alphabet `A`, `r ≥ 2`, and let `τ ∈ (0, 1]` be a
lower bound for the mass outside any set of at most `r` letters. Let
`L_r = ⌈(r + 1)(1 + log(12(r + 1)))⌉` (`Lr`) and `β_r = 4 L_r` (`βr`).

Main results:
* `Ex_shuf_eq`: the expectation of `shuf r` over words of independent letters equals the
  probability that the word itself has no strictly decreasing subsequence of length `r + 1`.
* `edge_many_heavy`: if `r + 1` letters have probability at least `θ` each, the expectation of
  `shuf r` over words of length `n` is at most `(r + 1)(1 - θ)^⌊n/(r + 1)⌋`. The word is cut into
  `r + 1` consecutive blocks, and if block `i` holds the `i`-th largest of these letters for every
  `i`, the word has a strictly decreasing subsequence of length `r + 1` (`noRej_le_miss`); block
  `i` misses its letter with probability at most `(1 - θ)^⌊n/(r + 1)⌋` (`Ex_missBlk`).
* `shuf_inj_le`: a word with `m` pairwise distinct letters has `shuf r ≤ r^(2m)/m!`.
* `new_letter_runs`, `edge_few_heavy`: if letters of probability at most `θ` carry mass at least
  `τ` and `m θ ≤ τ/2`, then each run of `s` letters adds a new letter with probability at least
  `1 - (1 - τ/2)^s` as long as fewer than `m` letters have been seen, and for `m ≥ e² r²` the
  expectation of `shuf r` over words of length `n` is at most `e^(-m) + m (1 - τ/2)^⌊n/m⌋`.
* `heavy_edge_two`: the expectation of `shuf r` over words of length `N` is at most `1/3` once
  `N τ ≥ 4 e² r² β_r / (1 - e^(-β_r))`. With `m = ⌈e² r²⌉` and `θ = τ/(2m)`, either `r + 1`
  letters have probability at least `θ` (first bound), or the letters of probability below `θ`
  carry mass at least `τ` (second bound).

Content lemmas: `heavy_edge_two_hyp` (the hypotheses hold together for the uniform law on three
letters with `r = 2`, `τ = 1/3` and a suitable `N`), `heavy_edge_two_example` (the bound then
applies) and `heavy_edge_two_zero` (with no copies the expectation is `1`, so the condition on `N`
is needed).
-/

namespace TTNSTest

open Finset Real
open scoped Nat

/-- `L_r = ⌈(r + 1)(1 + log(12(r + 1)))⌉`. -/
noncomputable def Lr (r : ℕ) : ℕ := ⌈((r : ℝ) + 1) * (1 + log (12 * ((r : ℝ) + 1)))⌉₊

/-- `β_r = 4 L_r`. -/
noncomputable def βr (r : ℕ) : ℝ := 4 * (Lr r : ℝ)

variable {A : Type*} [Fintype A] [LinearOrder A] {q : A → ℝ}

/-- Expectation of a product of functions of the single letters. -/
lemma Ex_prod_pos {n : ℕ} (g : Fin n → A → ℝ) :
    Ex q n (fun w => ∏ c, g c (w c)) = ∏ c, ∑ a, q a * g c a := by
  unfold Ex
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => prod_mul_distrib.symm

/-- Reordering the positions of a word of independent letters does not change expectations. -/
lemma Ex_comp_perm {n : ℕ} (F : (Fin n → A) → ℝ) (σ : Equiv.Perm (Fin n)) :
    Ex q n (fun w => F (w ∘ σ)) = Ex q n F := by
  unfold Ex
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl A)) _ _ (fun w => ?_)
  have he : (Equiv.arrowCongr σ.symm (Equiv.refl A)) w = w ∘ σ := by
    funext c
    simp [Equiv.arrowCongr_apply]
  show (∏ c, q (w c)) * F (w ∘ σ) =
    (∏ c, q ((Equiv.arrowCongr σ.symm (Equiv.refl A)) w c)) *
      F ((Equiv.arrowCongr σ.symm (Equiv.refl A)) w)
  rw [he]
  congr 1
  exact (Equiv.prod_comp σ (fun c => q (w c))).symm

open Classical in
/-- Indicator that a word has no strictly decreasing subsequence of length `r + 1`. -/
noncomputable def noRej (r : ℕ) {n : ℕ} (w : Fin n → A) : ℝ := if RejL r w then 0 else 1

/-- The expectation of `shuf r` over words of independent letters is the probability that the
word itself has no strictly decreasing subsequence of length `r + 1`. -/
theorem Ex_shuf_eq (r n : ℕ) : Ex q n (shuf r) = Ex q n (noRej r) := by
  have hs : ∀ w : Fin n → A,
      shuf r w = (∑ σ : Equiv.Perm (Fin n), noRej r (w ∘ σ)) / n ! := by
    intro w
    unfold shuf
    congr 1
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun σ _ => ?_
    unfold noRej
    by_cases h : RejL r (w ∘ ⇑σ) <;> simp [h]
  have h1 : Ex q n (shuf r) =
      (∑ σ : Equiv.Perm (Fin n), Ex q n (fun w => noRej r (w ∘ σ))) / n ! := by
    unfold Ex
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [hs, mul_div_assoc', mul_sum]
  have h2 : ∀ σ : Equiv.Perm (Fin n), Ex q n (fun w => noRej r (w ∘ σ)) = Ex q n (noRej r) :=
    fun σ => Ex_comp_perm (noRej r) σ
  rw [h1, sum_congr rfl fun σ _ => h2 σ, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-! ### Many likely letters -/

/-- Indicator that no position `c` with `c / ℓ = i` carries the letter `a`. -/
noncomputable def missBlk {n : ℕ} (ℓ i : ℕ) (a : A) (w : Fin n → A) : ℝ :=
  ∏ c : Fin n, if (c : ℕ) / ℓ = i then (if w c = a then 0 else 1) else 1

lemma missBlk_nonneg {n : ℕ} (ℓ i : ℕ) (a : A) (w : Fin n → A) : 0 ≤ missBlk ℓ i a w :=
  prod_nonneg fun c _ => by split_ifs <;> norm_num

/-- If for every `i` the block of positions `c` with `c / ℓ = i` holds the letter `a i`, and `a`
is strictly decreasing, the word has a strictly decreasing subsequence of length `r + 1`. -/
lemma noRej_le_miss (r ℓ : ℕ) {n : ℕ} (a : Fin (r + 1) → A) (ha : StrictAnti a)
    (w : Fin n → A) : noRej r w ≤ ∑ i : Fin (r + 1), missBlk ℓ i (a i) w := by
  have h0 : ∀ i : Fin (r + 1), 0 ≤ missBlk ℓ i (a i) w := fun i => missBlk_nonneg _ _ _ _
  unfold noRej
  split_ifs with hR
  · exact sum_nonneg fun i _ => h0 i
  · by_contra hlt
    push_neg at hlt
    have hall : ∀ i : Fin (r + 1), ∃ c : Fin n, (c : ℕ) / ℓ = i ∧ w c = a i := by
      intro i
      by_contra hne
      push_neg at hne
      have h1 : missBlk ℓ i (a i) w = 1 := by
        unfold missBlk
        refine prod_eq_one fun c _ => ?_
        show (if (c : ℕ) / ℓ = i then (if w c = a i then (0 : ℝ) else 1) else 1) = 1
        by_cases hc : (c : ℕ) / ℓ = i
        · rw [if_pos hc, if_neg (hne c hc)]
        · rw [if_neg hc]
      have h2 := single_le_sum (f := fun j : Fin (r + 1) => missBlk ℓ j (a j) w)
        (fun j _ => h0 j) (mem_univ i)
      simp only [h1] at h2
      linarith
    choose p hp using hall
    apply hR
    refine ⟨p, fun i j hij => ?_, fun i j hij => ?_⟩
    · by_contra hle
      have hle' : (p j : ℕ) ≤ p i := Fin.le_iff_val_le_val.mp (not_lt.mp hle)
      have h3 : (p j : ℕ) / ℓ ≤ (p i : ℕ) / ℓ := by gcongr
      rw [(hp i).1, (hp j).1] at h3
      have h4 : (i : ℕ) < j := hij
      omega
    · show w (p j) < w (p i)
      rw [(hp i).2, (hp j).2]
      exact ha hij

/-- A block of at least `ℓ` positions misses a letter `a` with probability at most
`(1 - q a)^ℓ`. -/
lemma Ex_missBlk (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {n : ℕ} (ℓ i : ℕ) (a : A)
    (hn : (i + 1) * ℓ ≤ n) : Ex q n (missBlk ℓ i a) ≤ (1 - q a) ^ ℓ := by
  have hqa : q a ≤ 1 := by
    have := single_le_sum (f := q) (fun b _ => hq b) (mem_univ a)
    linarith
  have hrow : ∑ x, q x * (if x = a then (0 : ℝ) else 1) = 1 - q a := by
    have h3 : ∀ x, q x * (if x = a then (0 : ℝ) else 1) = q x - (if x = a then q x else 0) := by
      intro x; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => h3 x, sum_sub_distrib, hsum]
    simp
  have h1 : Ex q n (missBlk ℓ i a) =
      ∏ c : Fin n, (if (c : ℕ) / ℓ = i then 1 - q a else 1) := by
    refine (Ex_prod_pos (fun (c : Fin n) x =>
      if (c : ℕ) / ℓ = i then (if x = a then (0 : ℝ) else 1) else 1)).trans
      (prod_congr rfl fun c _ => ?_)
    by_cases hc : (c : ℕ) / ℓ = i
    · simp only [if_pos hc]
      exact hrow
    · simp only [if_neg hc, mul_one]
      exact hsum
  have hcard : ℓ ≤ #(univ.filter fun c : Fin n => (c : ℕ) / ℓ = i) := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hℓ
    · rw [h0]; exact Nat.zero_le _
    have hlt : ∀ j : Fin ℓ, i * ℓ + (j : ℕ) < n := fun j => by
      have h1 := j.isLt
      have h2 : (i + 1) * ℓ = i * ℓ + ℓ := add_one_mul i ℓ
      omega
    calc ℓ = #(univ : Finset (Fin ℓ)) := by rw [card_univ, Fintype.card_fin]
      _ ≤ _ := by
        refine card_le_card_of_injOn (fun j : Fin ℓ => (⟨i * ℓ + j, hlt j⟩ : Fin n)) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
          have hlo : i ≤ (i * ℓ + j) / ℓ :=
            (Nat.le_div_iff_mul_le hℓ).mpr (Nat.le_add_right _ _)
          have hhi : (i * ℓ + j) / ℓ < i + 1 := (Nat.div_lt_iff_lt_mul hℓ).mpr (by
            have h1 := j.isLt
            have h2 : (i + 1) * ℓ = i * ℓ + ℓ := add_one_mul i ℓ
            omega)
          omega
        · intro j _ j' _ h
          have h' : i * ℓ + (j : ℕ) = i * ℓ + j' := congrArg Fin.val h
          exact Fin.ext (by omega)
  rw [h1, prod_ite, prod_const, prod_const_one, mul_one]
  exact pow_le_pow_of_le_one (by linarith) (by linarith [hq a]) hcard

/-- If `r + 1` letters have probability at least `θ` each, the expectation of `shuf r` over words
of length `n` is at most `(r + 1)(1 - θ)^⌊n/(r + 1)⌋`. -/
theorem edge_many_heavy (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (r : ℕ) {n : ℕ}
    (a : Fin (r + 1) → A) (ha : StrictAnti a) {θ : ℝ} (hθ : ∀ i, θ ≤ q (a i)) :
    Ex q n (shuf r) ≤ ((r : ℝ) + 1) * (1 - θ) ^ (n / (r + 1)) := by
  set ℓ := n / (r + 1) with hℓ
  have hqa : ∀ i, q (a i) ≤ 1 := fun i => by
    have := single_le_sum (f := q) (fun b _ => hq b) (mem_univ (a i))
    linarith
  rw [Ex_shuf_eq]
  calc Ex q n (noRej r) ≤ Ex q n (fun w => ∑ i : Fin (r + 1), missBlk ℓ i (a i) w) :=
        Ex_mono hq fun w => noRej_le_miss r ℓ a ha w
    _ = ∑ i : Fin (r + 1), Ex q n (missBlk ℓ i (a i)) := by
        unfold Ex
        simp_rw [mul_sum]
        exact sum_comm
    _ ≤ ∑ _i : Fin (r + 1), (1 - θ) ^ ℓ := by
        refine sum_le_sum fun i _ => ?_
        have hi : ((i : ℕ) + 1) * ℓ ≤ n := by
          calc ((i : ℕ) + 1) * ℓ ≤ (r + 1) * ℓ := by
                have := i.isLt
                gcongr
                omega
            _ ≤ n := Nat.mul_div_le n (r + 1)
        refine (Ex_missBlk hq hsum ℓ i (a i) hi).trans ?_
        exact pow_le_pow_left₀ (by linarith [hqa i]) (by linarith [hθ i]) ℓ
    _ = ((r : ℝ) + 1) * (1 - θ) ^ ℓ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-! ### Many letters of small probability -/

/-- A word with pairwise distinct letters: `shuf r ≤ r^(2m)/m!`. -/
theorem shuf_inj_le (r : ℕ) {m : ℕ} (v : Fin m → A) (hv : Function.Injective v) :
    shuf r v ≤ (r : ℝ) ^ (2 * m) / m ! := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin m), ρ = Tuple.sort v := ⟨_, rfl⟩
  have hg : StrictMono (v ∘ ρ) := by
    rw [hρ]
    exact (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
  have key : ∀ σ : Equiv.Perm (Fin m), RejL r (v ∘ σ) ↔ RejL r ⇑(ρ⁻¹ * σ) := by
    intro σ
    have e : v ∘ ⇑σ = (v ∘ ρ) ∘ ⇑(ρ⁻¹ * σ) := by
      funext c
      simp [Equiv.Perm.coe_mul]
    rw [e]
    constructor
    · rintro ⟨f, hf, hf'⟩
      exact ⟨f, hf, fun x y hxy => hg.lt_iff_lt.mp (hf' hxy)⟩
    · rintro ⟨f, hf, hf'⟩
      exact ⟨f, hf, fun x y hxy => hg (hf' hxy)⟩
  have hc : #(univ.filter fun σ : Equiv.Perm (Fin m) => ¬ RejL r (v ∘ σ)) ≤ r ^ (2 * m) := by
    calc #(univ.filter fun σ : Equiv.Perm (Fin m) => ¬ RejL r (v ∘ σ))
        = #(univ.filter fun σ : Equiv.Perm (Fin m) => ρ⁻¹ * σ ∈
            univ.filter fun σ : Equiv.Perm (Fin m) => ¬ RejL r (σ : Fin m → Fin m)) := by
          congr 1
          ext σ
          simp only [mem_filter, mem_univ, true_and, key σ]
      _ = #(univ.filter fun σ : Equiv.Perm (Fin m) => ¬ RejL r (σ : Fin m → Fin m)) :=
          shuf_card_mul_left _ _
      _ ≤ r ^ (2 * m) := card_noRej_le m r
  have hc' : (#(univ.filter fun σ : Equiv.Perm (Fin m) => ¬ RejL r (v ∘ σ)) : ℝ) ≤
      (r : ℝ) ^ (2 * m) := by
    exact_mod_cast hc
  unfold shuf
  convert div_le_div_of_nonneg_right hc' (Nat.cast_nonneg (m !))

/-- Runs of `s` letters: while fewer than `m` letters have been seen, letters of probability at
most `θ` with total mass at least `τ` leave mass at least `τ/2` unseen, so a run adds a new
letter with probability at least `1 - (1 - τ/2)^s`. -/
theorem new_letter_runs (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {m s : ℕ} {τ θ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hθ0 : 0 ≤ θ) (U0 : Finset A) (hlight : ∀ a ∈ U0, q a ≤ θ)
    (hmass : τ ≤ ∑ a ∈ U0, q a) (hmθ : (m : ℝ) * θ ≤ τ / 2) :
    ∀ k, k ≤ m → ∀ L, L = k * s → (1 - (1 - τ / 2) ^ s) ^ k ≤ Ex q L (atLeast k) := by
  have hp0 : 0 ≤ (1 - τ / 2) ^ s := pow_nonneg (by linarith) s
  have hp1 : (1 - τ / 2) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  intro k
  induction k with
  | zero =>
    intro _ L hL
    have h1 : ∀ w : Fin L → A, atLeast 0 w = 1 := fun w => if_pos (Nat.zero_le _)
    rw [pow_zero, show atLeast 0 = fun _ : Fin L → A => (1 : ℝ) from funext h1, Ex_one hsum]
  | succ k ih =>
    intro hk L hL
    obtain rfl : L = k * s + s := by rw [hL]; ring
    rw [Ex_append, pow_succ']
    have hstep : ∀ w1 : Fin (k * s) → A,
        (1 - (1 - τ / 2) ^ s) * atLeast k w1 ≤
          Ex q s (fun w2 => atLeast (k + 1) (Fin.append w1 w2)) := by
      intro w1
      by_cases h1 : k ≤ (univ.image w1).card
      · rw [show atLeast k w1 = 1 from if_pos h1, mul_one]
        by_cases h2 : k + 1 ≤ (univ.image w1).card
        · have hall : ∀ w2 : Fin s → A, atLeast (k + 1) (Fin.append w1 w2) = 1 :=
            fun w2 => if_pos (h2.trans (card_le_card (image_append_left w1 w2)))
          rw [show (fun w2 : Fin s → A => atLeast (k + 1) (Fin.append w1 w2)) =
            fun _ => (1 : ℝ) from funext hall, Ex_one hsum]
          linarith
        · set S := univ.image w1 with hS
          have hSk : (S.card : ℝ) ≤ m := by exact_mod_cast (show S.card ≤ m by omega)
          set U := U0.filter (fun a => a ∉ S) with hU
          have hUmass : τ / 2 ≤ ∑ a ∈ U, q a := by
            have hsplit : ∑ a ∈ U0.filter (fun a => a ∈ S), q a + ∑ a ∈ U, q a =
                ∑ a ∈ U0, q a :=
              sum_filter_add_sum_filter_not U0 (fun a => a ∈ S) q
            have hin : ∑ a ∈ U0.filter (fun a => a ∈ S), q a ≤ (S.card : ℝ) * θ := by
              calc ∑ a ∈ U0.filter (fun a => a ∈ S), q a
                  ≤ ∑ _a ∈ U0.filter (fun a => a ∈ S), θ :=
                    sum_le_sum fun a ha => hlight a (mem_filter.mp ha).1
                _ = (#(U0.filter (fun a => a ∈ S)) : ℝ) * θ := by rw [sum_const, nsmul_eq_mul]
                _ ≤ (S.card : ℝ) * θ := by
                    apply mul_le_mul_of_nonneg_right _ hθ0
                    exact_mod_cast card_le_card (fun a ha => (mem_filter.mp ha).2)
            have : (S.card : ℝ) * θ ≤ m * θ := mul_le_mul_of_nonneg_right hSk hθ0
            linarith
          have hpt : ∀ w2 : Fin s → A,
              1 - 1 * ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1) ≤
                atLeast (k + 1) (Fin.append w1 w2) := by
            intro w2
            by_cases hall : ∀ j, w2 j ∉ U
            · have hone : ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1) = 1 :=
                prod_eq_one fun j _ => if_neg (hall j)
              rw [hone]
              have := atLeast_nonneg (k + 1) (Fin.append w1 w2)
              linarith
            · push_neg at hall
              obtain ⟨j, hj⟩ := hall
              have hjS : w2 j ∉ S := (mem_filter.mp hj).2
              have hsub : insert (w2 j) S ⊆ univ.image (Fin.append w1 w2) :=
                insert_subset (mem_image.mpr ⟨Fin.natAdd _ j, mem_univ _, by simp⟩)
                  (image_append_left w1 w2)
              have hcard := card_le_card hsub
              rw [card_insert_of_notMem hjS] at hcard
              rw [show atLeast (k + 1) (Fin.append w1 w2) = 1 from if_pos (by omega)]
              have : 0 ≤ ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1) :=
                prod_nonneg fun j _ => by split_ifs <;> norm_num
              linarith
          have hprod : Ex q s (fun w2 => ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1)) =
              (∑ a, q a * (if a ∈ U then (0 : ℝ) else 1)) ^ s :=
            Ex_prod s (fun a => if a ∈ U then (0 : ℝ) else 1)
          have he : ∑ a, q a * (if a ∈ U then (0 : ℝ) else 1) = 1 - ∑ a ∈ U, q a := by
            have h3 : ∑ a, q a * (if a ∈ U then (1 : ℝ) else 0) = ∑ a ∈ U, q a := by
              simp only [mul_ite, mul_one, mul_zero]
              rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            have h4 : ∑ a, q a * (if a ∈ U then (0 : ℝ) else 1) +
                ∑ a, q a * (if a ∈ U then (1 : ℝ) else 0) = 1 := by
              rw [← sum_add_distrib]
              refine (sum_congr rfl fun a _ => ?_).trans hsum
              split_ifs <;> ring
            linarith
          have hU1 : ∑ a ∈ U, q a ≤ 1 := by
            have := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun a _ _ => hq a)
            linarith
          calc 1 - (1 - τ / 2) ^ s
              ≤ 1 - 1 * Ex q s (fun w2 => ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1)) := by
                rw [hprod, he, one_mul]
                have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ∑ a ∈ U, q a)
                  (by linarith : 1 - ∑ a ∈ U, q a ≤ 1 - τ / 2) s
                linarith
            _ = Ex q s (fun w2 => 1 - 1 * ∏ j, (if w2 j ∈ U then (0 : ℝ) else 1)) :=
                (Ex_const_sub hsum 1 _).symm
            _ ≤ _ := Ex_mono hq hpt
      · rw [show atLeast k w1 = 0 from if_neg h1, mul_zero]
        exact Ex_nonneg hq fun w2 => atLeast_nonneg _ _
    calc (1 - (1 - τ / 2) ^ s) * (1 - (1 - τ / 2) ^ s) ^ k
        ≤ (1 - (1 - τ / 2) ^ s) * Ex q (k * s) (atLeast k) :=
          mul_le_mul_of_nonneg_left (ih (by omega) _ rfl) (by linarith)
      _ = Ex q (k * s) (fun w1 => (1 - (1 - τ / 2) ^ s) * atLeast k w1) := by
          unfold Ex; rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
      _ ≤ _ := Ex_mono hq hstep

/-- If letters of probability at most `θ` carry mass at least `τ`, `m θ ≤ τ/2` and
`m ≥ e² r²`, the expectation of `shuf r` over words of length `n` is at most
`e^(-m) + m (1 - τ/2)^⌊n/m⌋`. -/
theorem edge_few_heavy (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {r : ℕ} (hr : 0 < r)
    {τ θ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hθ0 : 0 ≤ θ) (U0 : Finset A)
    (hlight : ∀ a ∈ U0, q a ≤ θ) (hmass : τ ≤ ∑ a ∈ U0, q a) {m : ℕ}
    (hmθ : (m : ℝ) * θ ≤ τ / 2) (hm : exp 1 ^ 2 * (r : ℝ) ^ 2 ≤ m) (n : ℕ) :
    Ex q n (shuf r) ≤ exp (-(m : ℝ)) + m * (1 - τ / 2) ^ (n / m) := by
  set s := n / m with hs
  set c := 1 - exp (-(m : ℝ)) with hc
  have he0 : 0 ≤ exp (-(m : ℝ)) := (exp_pos _).le
  have he1 : exp (-(m : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hpt : ∀ w : Fin (m * s) → A, shuf r w ≤ 1 - c * atLeast m w := by
    intro w
    unfold atLeast
    split_ifs with h
    · obtain ⟨G, hG⟩ := exists_inj_of_card w h
      have h1 := shuf_le_restrict r w G hG.of_comp
      have h2 := shuf_inj_le r (w ∘ G) hG
      have h3 := perm_tail hr hm
      linarith
    · have := shuf_le_one r w
      linarith
  have hp0 : 0 ≤ (1 - τ / 2) ^ s := pow_nonneg (by linarith) s
  have hp1 : (1 - τ / 2) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hruns : (1 - (1 - τ / 2) ^ s) ^ m ≤ Ex q (m * s) (atLeast m) :=
    new_letter_runs hq hsum hτ0 hτ1 hθ0 U0 hlight hmass hmθ m le_rfl _ rfl
  have hbern : 1 - m * (1 - τ / 2) ^ s ≤ (1 - (1 - τ / 2) ^ s) ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - τ / 2) ^ s by linarith) m
    have e1 : (1 : ℝ) + -(1 - τ / 2) ^ s = 1 - (1 - τ / 2) ^ s := by ring
    rw [e1] at h
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  calc Ex q n (shuf r) ≤ Ex q (m * s) (shuf r) :=
        Ex_shuf_antitone hq hsum r (Nat.mul_div_le n m)
    _ ≤ Ex q (m * s) (fun w => 1 - c * atLeast m w) := Ex_mono hq hpt
    _ = 1 - c * Ex q (m * s) (atLeast m) := Ex_const_sub hsum c _
    _ ≤ 1 - c * (1 - m * (1 - τ / 2) ^ s) := by
        have := mul_le_mul_of_nonneg_left (hbern.trans hruns) hc0
        linarith
    _ ≤ exp (-(m : ℝ)) + m * (1 - τ / 2) ^ s := by
        have hmp : 0 ≤ (m : ℝ) * (1 - τ / 2) ^ s := mul_nonneg (Nat.cast_nonneg _) hp0
        have := mul_le_of_le_one_left hmp hc1
        linarith

/-! ### The threshold -/

/-- Single heavy edge, second threshold: for a law `q` whose mass outside any `r` letters is at
least `τ`, the expectation of `shuf r` over `N` independent letters is at most `1/3` once
`N τ ≥ 4 e² r² β_r / (1 - e^(-β_r))`. -/
theorem heavy_edge_two (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {r : ℕ} (hr : 2 ≤ r) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ L : Finset A, L.card ≤ r → τ ≤ ∑ a ∈ Lᶜ, q a)
    (N : ℕ) (hN : 4 * exp 1 ^ 2 * (r : ℝ) ^ 2 * βr r / (1 - exp (-βr r)) ≤ N * τ) :
    ∑ u : Fin N → A, (∏ c, q (u c)) * shuf r u ≤ 1 / 3 := by
  show Ex q N (shuf r) ≤ 1 / 3
  have hr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set X : ℝ := (r : ℝ) + 1 with hX
  have hX3 : 3 ≤ X := by linarith
  have hlog : 0 ≤ log (12 * X) := log_nonneg (by linarith)
  have hL : X * (1 + log (12 * X)) ≤ (Lr r : ℝ) := Nat.le_ceil _
  have hXlog : 3 * log (12 * X) ≤ X * log (12 * X) := mul_le_mul_of_nonneg_right hX3 hlog
  have hβ : 4 * (X * (1 + log (12 * X))) ≤ βr r := by unfold βr; linarith
  have hβ0 : 0 < βr r := by linarith
  have he1 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hE4 : 4 ≤ exp 1 ^ 2 := by nlinarith
  have hr4 : 4 ≤ (r : ℝ) ^ 2 := by nlinarith
  have hE16 : 16 ≤ exp 1 ^ 2 * (r : ℝ) ^ 2 := by
    have := mul_le_mul hE4 hr4 (by norm_num) (by positivity)
    linarith
  -- the condition on `N` without the denominator
  have hNτ : 4 * exp 1 ^ 2 * (r : ℝ) ^ 2 * βr r ≤ N * τ := by
    have hd1 : 1 - exp (-βr r) ≤ 1 := by linarith [exp_pos (-βr r)]
    have hd0 : 0 < 1 - exp (-βr r) := by
      have h := exp_lt_exp.mpr (show -βr r < 0 by linarith)
      rw [exp_zero] at h
      linarith
    have h0 : 0 ≤ 4 * exp 1 ^ 2 * (r : ℝ) ^ 2 * βr r := mul_nonneg (by positivity) hβ0.le
    refine le_trans ?_ hN
    rw [le_div_iff₀ hd0]
    exact mul_le_of_le_one_right h0 hd1
  -- `m = ⌈e² r²⌉` and `θ = τ / (2m)`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈exp 1 ^ 2 * (r : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hm1 : exp 1 ^ 2 * (r : ℝ) ^ 2 ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) < exp 1 ^ 2 * (r : ℝ) ^ 2 + 1 := by
    rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := by linarith
  have hkey : 2 * (m : ℝ) * βr r ≤ N * τ := by
    have h1 : 2 * (m : ℝ) ≤ 4 * (exp 1 ^ 2 * (r : ℝ) ^ 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hβ0.le
    linarith
  set θ : ℝ := τ / (2 * m) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hτ0.le (by positivity)
  have hmθ : (m : ℝ) * θ = τ / 2 := by
    rw [hθ]
    field_simp
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith
  have hθN : βr r ≤ θ * N := by
    rw [hθ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  by_cases hcase : r + 1 ≤ (univ.filter fun a => θ ≤ q a).card
  · -- `r + 1` letters of probability at least `θ`
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcase
    have ha : StrictAnti fun i : Fin (r + 1) => T.orderEmbOfFin hTc (Fin.rev i) :=
      fun i j hij => (T.orderEmbOfFin hTc).strictMono (Fin.rev_lt_rev.mpr hij)
    have hθa : ∀ i : Fin (r + 1), θ ≤ q (T.orderEmbOfFin hTc (Fin.rev i)) :=
      fun i => (mem_filter.mp (hT (T.orderEmbOfFin_mem hTc _))).2
    refine (edge_many_heavy hq hsum r _ ha hθa).trans ?_
    rw [← hX]
    set ℓ := N / (r + 1) with hℓ
    have hNℓ : (N : ℝ) ≤ (ℓ + 1) * X := by
      have h : N < N / (r + 1) * (r + 1) + (r + 1) := Nat.lt_div_mul_add (by omega)
      have h' : (N : ℝ) < (ℓ : ℝ) * X + X := by rw [hX]; exact_mod_cast h
      linarith
    have hθℓ : 3 + 4 * log (12 * X) ≤ θ * ℓ := by
      have h1 : θ * N ≤ θ * ((ℓ + 1) * X) := mul_le_mul_of_nonneg_left hNℓ hθ0
      have h2 : θ * X ≤ X := mul_le_of_le_one_left (by linarith) hθ1
      have h3 : X * (3 + 4 * log (12 * X)) ≤ X * (θ * ℓ) := by linarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    have hpow : (1 - θ) ^ ℓ ≤ exp (-log (3 * X)) := by
      calc (1 - θ) ^ ℓ ≤ exp (-θ) ^ ℓ :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg θ) ℓ
        _ = exp (ℓ * -θ) := (exp_nat_mul (-θ) ℓ).symm
        _ ≤ exp (-log (3 * X)) := by
            apply exp_le_exp.mpr
            have : log (3 * X) ≤ log (12 * X) := log_le_log (by linarith) (by linarith)
            linarith
    have hX0 : X ≠ 0 := (show (0 : ℝ) < X by linarith).ne'
    calc X * (1 - θ) ^ ℓ ≤ X * exp (-log (3 * X)) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = 1 / 3 := by
          rw [exp_neg, exp_log (by linarith), mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hX0,
            one_mul, one_div]
  · -- the letters of probability below `θ` carry mass at least `τ`
    push_neg at hcase
    have hHv : (univ.filter fun a => θ ≤ q a).card ≤ r := by omega
    have hmass := hτ _ hHv
    have hlight : ∀ a ∈ (univ.filter fun a => θ ≤ q a)ᶜ, q a ≤ θ := by
      intro a ha
      rw [mem_compl, mem_filter] at ha
      push_neg at ha
      exact (ha (mem_univ a)).le
    refine (edge_few_heavy hq hsum (by omega) hτ0.le hτ1 hθ0 _ hlight hmass hmθ.le hm1 N).trans ?_
    set s := N / m with hs
    have hNs : (N : ℝ) ≤ (s + 1) * m := by
      have h : N < N / m * m + m := Nat.lt_div_mul_add (by exact_mod_cast hm0)
      have h' : (N : ℝ) < (s : ℝ) * m + m := by exact_mod_cast h
      linarith
    have hτs : 2 * βr r - 1 ≤ τ * s := by
      have h1 : τ * N ≤ τ * ((s + 1) * m) := mul_le_mul_of_nonneg_left hNs hτ0.le
      have h2 : τ * m ≤ m := mul_le_of_le_one_left hm0.le hτ1
      have h3 : (m : ℝ) * (2 * βr r - 1) ≤ m * (τ * s) := by linarith
      exact le_of_mul_le_mul_left h3 hm0
    have hP : (1 - τ / 2) ^ s ≤ exp (-(βr r - 1 / 2)) := by
      calc (1 - τ / 2) ^ s ≤ exp (-(τ / 2)) ^ s :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) s
        _ = exp (s * -(τ / 2)) := (exp_nat_mul _ s).symm
        _ ≤ exp (-(βr r - 1 / 2)) := exp_le_exp.mpr (by linarith)
    have he2 : exp 1 ^ 2 = exp 2 := by rw [← exp_nat_mul]; norm_num
    have hbig : 4 * (m : ℝ) ≤ exp (βr r - 1 / 2) := by
      have h1 : 2 + (log (12 * X) + log (12 * X)) ≤ βr r - 1 / 2 := by linarith
      have h2 : exp (2 + (log (12 * X) + log (12 * X))) =
          exp 1 ^ 2 * ((12 * X) * (12 * X)) := by
        rw [exp_add, exp_add, exp_log (by linarith), he2]
      have h3 : (r : ℝ) ^ 2 ≤ X * X := by rw [hX]; nlinarith
      have h4 : exp 1 ^ 2 * (8 * (r : ℝ) ^ 2) ≤ exp 1 ^ 2 * ((12 * X) * (12 * X)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have h5 := exp_le_exp.mpr h1
      rw [h2] at h5
      linarith
    have hm3 : exp (-(m : ℝ)) ≤ exp (-3) := exp_le_exp.mpr (by linarith)
    have h12 := exp_neg_three_lt
    have hmP : (m : ℝ) * (1 - τ / 2) ^ s ≤ 1 / 4 := by
      have h1 : (m : ℝ) * (1 - τ / 2) ^ s ≤ m * exp (-(βr r - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hP hm0.le
      have h2 : (m : ℝ) * exp (-(βr r - 1 / 2)) ≤ 1 / 4 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        linarith
      linarith
    linarith

/-! ### Content -/

/-- Content: the hypotheses of `heavy_edge_two` hold together for the uniform law on three
letters with `r = 2`, `τ = 1/3` and a suitable number `N` of copies. -/
theorem heavy_edge_two_hyp :
    (∀ _a : Fin 3, (0 : ℝ) ≤ 1 / 3) ∧ ∑ _a : Fin 3, (1 / 3 : ℝ) = 1 ∧
      (∀ L : Finset (Fin 3), L.card ≤ 2 → (1 / 3 : ℝ) ≤ ∑ _a ∈ Lᶜ, (1 / 3 : ℝ)) ∧
      ∃ N : ℕ, 4 * exp 1 ^ 2 * ((2 : ℕ) : ℝ) ^ 2 * βr 2 / (1 - exp (-βr 2)) ≤
        (N : ℝ) * (1 / 3) := by
  refine ⟨fun _ => by norm_num, by norm_num, fun L hL => ?_, ?_⟩
  · have h : 1 ≤ Lᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    rw [sum_const, nsmul_eq_mul]
    have : (1 : ℝ) ≤ Lᶜ.card := by exact_mod_cast h
    linarith
  · obtain ⟨N, hN⟩ :=
      exists_nat_ge (3 * (4 * exp 1 ^ 2 * ((2 : ℕ) : ℝ) ^ 2 * βr 2 / (1 - exp (-βr 2))))
    exact ⟨N, by linarith⟩

/-- Content: for the uniform law on three letters, `r = 2` and `τ = 1/3`, some number of copies
satisfies the condition of `heavy_edge_two`, so the expectation is at most `1/3`. -/
theorem heavy_edge_two_example :
    ∃ N : ℕ, ∑ u : Fin N → Fin 3, (∏ _c : Fin N, (1 / 3 : ℝ)) * shuf 2 u ≤ 1 / 3 := by
  obtain ⟨h0, h1, h2, N, hN⟩ := heavy_edge_two_hyp
  exact ⟨N, heavy_edge_two (q := fun _ => (1 / 3 : ℝ)) (r := 2) (τ := 1 / 3) h0 h1 le_rfl
    (by norm_num) (by norm_num) h2 N hN⟩

/-- Content: with no copies the expectation is `1`, so `heavy_edge_two` needs its condition on
`N`. -/
theorem heavy_edge_two_zero :
    ∑ u : Fin 0 → Fin 3, (∏ _c : Fin 0, (1 / 3 : ℝ)) * shuf 2 u = 1 :=
  heavy_edge_zero (q := fun _ : Fin 3 => (1 / 3 : ℝ)) (by norm_num) (by norm_num)

#print axioms heavy_edge_two
#print axioms heavy_edge_two_example
#print axioms heavy_edge_two_zero
#print axioms Ex_shuf_eq

end TTNSTest
