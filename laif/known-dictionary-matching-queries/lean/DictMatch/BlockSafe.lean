import DictMatch.Program

/-!
# Safety of the block program

On every path along which all answers are good, the output of `blockProg` is correct (`block_safe`), after at most
six queries.
-/

namespace DictMatch

open QueryModel QueryModel.Prog Classical

variable {α : Type} [Inhabited α]

theorem IdealCost.mono {β γ : Type} {p : Prog (FDQ β) (FDR β) γ} {n n' : ℕ} (h : IdealCost p n) (hn : n ≤ n') :
    IdealCost p n' := by
  induction h generalizing n' with
  | pure a n => exact .pure a n'
  | query q k n hq hk ih => exact .query q k n' (fun r => (hq r).trans hn) (fun r => ih r (by omega))

theorem walkBudget_ideal {β : Type} {Z : Finset (List β)} (hZ : Z.Nonempty) (U d m : ℕ) (hc : Z.card ≤ d)
    (hh : ∀ z ∈ Z, z.length ≤ m) : IdealCost (walkProg Z U) (walkBudget d m) := by
  refine (walk_cost hZ U m hh).mono ?_
  unfold walkBudget
  have h1 : Nat.log 2 Z.card ≤ Nat.log 2 d := Nat.log_mono_right hc
  have h2 : Nat.sqrt ((Nat.log 2 Z.card + 1) * m) ≤ Nat.sqrt ((Nat.log 2 d + 1) * m) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (by omega))
  omega

theorem lastBreak_isLam {x : ℕ → α} {q s m : ℕ} {lam : Option ℕ} (h : IsLastBreak x q (s - m) s lam) :
    IsLam x q s m lam := by
  cases lam with
  | none => intro j hj1 hj2; exact not_not.2 (h j (by omega) hj2)
  | some l =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h3, by omega, h2, fun j hj1 hj2 => not_not.2 (h4 j hj1 hj2)⟩

theorem firstBreak_isRho {x : ℕ → α} {q s L m n : ℕ} {rho : Option ℕ}
    (h : IsFirstBreak x q (s + L) (min n (s + L + m)) rho) : IsRho x q s L m n rho := by
  cases rho with
  | none => intro j hj1 hj2 hj3; exact h j hj1 (by omega)
  | some r =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by omega, by omega, h3, h4⟩

theorem leftParts_len {m n b : ℕ} {D : Finset (Fin m → α)} {M : List α} {z : List α}
    (hz : z ∈ (leftParts m n b D M).image List.reverse) : z.length ≤ m := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
  simp

theorem rightParts_len {m n b : ℕ} {D : Finset (Fin m → α)} {M : List α} {z : List α}
    (hz : z ∈ rightParts m n b D M) : z.length ≤ m := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
  simp

theorem alpha_safe {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (M : List α) (lam : Option ℕ) :
    SafeWithin (good0 x) (fun αs => ∀ l, lam = some l → IsLongestEnding x l (leftParts m n b D M) αs)
      (alphaProg m n b D M lam) 1 := by
  unfold alphaProg
  cases lam with
  | none => exact SafeWithin.pure _ (fun l hl => by simp at hl) 1
  | some l =>
    simp only
    split_ifs with hne
    · refine SafeWithin.query _ _ 0 fun r hr => SafeWithin.pure _ ?_ 0
      intro l' hl'
      cases hl'
      have hid := walkBudget_ideal hne (l + 1) D.card m
        (Finset.card_image_le.trans (leftParts_card_le m n b D M)) (fun z hz => leftParts_len hz)
      have hr' := hr hid
      subst hr'
      have hcor := walk_correct hne (uOf x true l) (l + 1)
      obtain ⟨⟨_, _, _, h2, _⟩, hmax⟩ := hcor.1
      exact left_glue x l _ _ hcor.2 h2 (fun z hz hzU hzi => hmax z.length ⟨z, hz, le_rfl, hzU, hzi⟩)
    · exact SafeWithin.pure _ (fun l' hl' => by
        cases hl'
        refine ⟨Or.inl rfl, fun p hp _ => ?_⟩
        exact absurd ⟨p.reverse, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩ hne) 1

theorem beta_safe {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (M : List α) (rho : Option ℕ)
    (hρ : ∀ r, rho = some r → r < n) :
    SafeWithin (good0 x) (fun βs => ∀ r, rho = some r → IsLongestStarting x n r (rightParts m n b D M) βs)
      (betaProg m n b D M rho) 1 := by
  unfold betaProg
  cases rho with
  | none => exact SafeWithin.pure _ (fun l hl => by simp at hl) 1
  | some r0 =>
    simp only
    split_ifs with hne
    · refine SafeWithin.query _ _ 0 fun r hr => SafeWithin.pure _ ?_ 0
      intro l' hl'
      cases hl'
      have hid := walkBudget_ideal hne (n - r0) D.card m
        ((rightParts_card_le m n b D M)) (fun z hz => rightParts_len hz)
      have hr' := hr hid
      subst hr'
      have hcor := walk_correct hne (uOf x false r0) (n - r0)
      obtain ⟨⟨_, _, _, h2, _⟩, hmax⟩ := hcor.1
      refine right_glue x n r0 _ _ (fun i hi => by simpa [uOf] using hcor.2 i hi) h2
        (fun z hz hzU hzi => hmax z.length ⟨z, hz, le_rfl, hzU, fun i hi => by simpa [uOf] using hzi i hi⟩)
        (by have := hρ r0 rfl; omega)
    · exact SafeWithin.pure _ (fun l' hl' => by
        cases hl'
        refine ⟨Or.inl rfl, fun p hp _ => ?_⟩
        exact absurd ⟨p, hp⟩ hne) 1

theorem decStart_out {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (hm : 1 ≤ m) (hbn : b + m ≤ n)
    {M : List α} (hM : M = wnd x (blockS m b) (blockL m)) {lam rho : Option ℕ} {αs βs : List α}
    (hlam : IsLam x (lp M) (blockS m b) m lam) (hrho : IsRho x (lp M) (blockS m b) (blockL m) m n rho)
    (hα : ∀ l, lam = some l → IsLongestEnding x l (leftParts m n b D M) αs)
    (hβ : ∀ r, rho = some r → IsLongestStarting x n r (rightParts m n b D M) βs) :
    BlockOut x m n D b (decStart m n b D M lam rho αs βs) := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  unfold decStart
  split_ifs with h
  · obtain ⟨hy, hδ, hl, hr⟩ := Classical.choose_spec h
    have hδ' := hδ
    rw [mem_deltaSet] at hδ'
    obtain ⟨hδw, hδn, _⟩ := hδ'
    have e1 : blockS m b = b + blockW m - 1 := rfl
    refine ⟨by omega, by omega, hδn, (Classical.choose h).1, hy, ?_⟩
    exact dec_occ_at D hm hbn hM hlam hrho hα hβ hy hδ hl hr
  · intro hh
    obtain ⟨y, hy, δ, hδ, hl, hr⟩ := (block_decide_iff D hm hbn hM hlam hrho hα hβ).2 hh
    exact h ⟨(y, δ), hy, hδ, hl, hr⟩

theorem window_mem {x : ℕ → α} {m n b : ℕ} {D : Finset (Fin m → α)} (hm : 1 ≤ m)
    (h : BlockHas x m n D b) : wnd x (blockS m b) (blockL m) ∈ candWindows m D := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  obtain ⟨t, hbt, htb, htn, y, hy, hocc⟩ := h
  have e1 : blockS m b = b + blockW m - 1 := rfl
  refine Finset.mem_image.2 ⟨(y, blockS m b - t), Finset.mem_product.2 ⟨hy, Finset.mem_range.2 (by omega)⟩, ?_⟩
  apply wnd_eq_of_getD
  intro k hk
  have := hocc (blockS m b - t + k) (by omega)
  have e : t + (blockS m b - t + k) = blockS m b + k := by omega
  rw [e] at this
  exact this.symm

/-- On every path with good answers, the output of the block program is correct after at most six queries. -/
theorem block_safe {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (hm : 1 ≤ m) (hbn : b + m ≤ n) :
    SafeWithin (good0 x) (BlockOut x m n D b) (blockProg m n b D) 6 := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  unfold blockProg
  refine SafeWithin.query _ _ 5 fun M hM => ?_
  change (wnd x (blockS m b) (blockL m) ∈ candWindows m D → M = wnd x (blockS m b) (blockL m)) at hM
  by_cases hL : M.length = blockL m
  · rw [if_pos hL]
    refine SafeWithin.query _ _ 4 fun ok hok => ?_
    change (ok = true ↔ wnd x (blockS m b) M.length = M) at hok
    by_cases hok' : ok = true
    · rw [if_pos hok']
      have hMeq : M = wnd x (blockS m b) (blockL m) := by
        have := hok.1 hok'
        rw [hL] at this; exact this.symm
      refine SafeWithin.query _ _ 3 fun lam hlam => ?_
      refine SafeWithin.query _ _ 2 fun rho hrho => ?_
      change IsLastBreak x (lp M) (blockS m b - m) (blockS m b) lam at hlam
      change IsFirstBreak x (lp M) (blockS m b + blockL m) (min n (blockS m b + blockL m + m)) rho at hrho
      have hlam' := lastBreak_isLam hlam
      have hrho' := firstBreak_isRho hrho
      have hρ : ∀ r, rho = some r → r < n := by
        intro r hr; subst hr
        have := hrho.2.1; omega
      refine safe_mono (safe_bind (alpha_safe (x := x) D M lam) (fun αs hαs => ?_)) (by omega : 1 + (1 + 0) ≤ 2)
      refine safe_bind (beta_safe (x := x) D M rho hρ) (fun βs hβs => ?_)
      exact SafeWithin.pure _ (decStart_out D hm hbn hMeq hlam' hrho' hαs hβs) 0
    · rw [if_neg hok']
      refine SafeWithin.pure _ ?_ 4
      intro hh
      have h1 := hM (window_mem hm hh)
      apply hok'
      apply hok.2
      rw [hL, ← h1]
  · rw [if_neg hL]
    refine SafeWithin.pure _ ?_ 5
    intro hh
    exact hL (by rw [hM (window_mem hm hh), wnd_length])

end DictMatch
