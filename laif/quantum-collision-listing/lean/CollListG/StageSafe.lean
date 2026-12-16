import CollListG.Safe

/-!
# Safety of a stage and of the run
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem rN_cast {N i : ℕ} (hN : 12 ≤ N) (hi : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3)) :
    ((rN N i : ℕ) : ℝ) = rg N (2 ^ i) := by
  have h2 := (rg_bounds (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (by exact_mod_cast hN)
    (one_le_pow₀ (by norm_num)) hi).1
  have hm : rg (N : ℝ) (2 ^ i) = ((min (min ⌈(N : ℝ) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3)⌉
      ⌈(N : ℝ) / Real.sqrt ((2 : ℝ) ^ i)⌉) ⌊(N : ℝ) / 4⌋ : ℤ) : ℝ) := by
    unfold rg; rw [Int.cast_min, Int.cast_min]
  set m : ℤ := min (min ⌈(N : ℝ) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3)⌉
      ⌈(N : ℝ) / Real.sqrt ((2 : ℝ) ^ i)⌉) ⌊(N : ℝ) / 4⌋ with hmdef
  rw [hm] at h2 ⊢
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.le
  unfold rN
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm0
  rw [hm, hk, Int.cast_natCast, Nat.floor_natCast]

theorem pow_lt_rpow {N i : ℕ} (h : (2 ^ i) ^ 3 < N ^ 2) : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1 : ((2 : ℝ) ^ i) ^ 3 < (N : ℝ) ^ 2 := by exact_mod_cast h
  have h2 : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  by_contra hc
  rw [not_lt] at hc
  have : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((2 : ℝ) ^ i) ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hc 3
  linarith

theorem Ist_spec {N r : ℕ} (hr : 0 < r) : (16 * N : ℝ) < r * 2 ^ (Ist N r) := by
  have h1 : 16 * N < r * (16 * N / r + 1) := Nat.lt_mul_div_succ _ hr
  have h2 : 16 * N / r + 1 ≤ 2 ^ Nat.clog 2 (16 * N / r + 1) := Nat.le_pow_clog (by norm_num) _
  have h3 : 16 * N < r * 2 ^ (Ist N r) := by
    unfold Ist
    rw [pow_succ]
    calc 16 * N < r * (16 * N / r + 1) := h1
      _ ≤ r * 2 ^ Nat.clog 2 (16 * N / r + 1) := Nat.mul_le_mul_left _ h2
      _ ≤ r * (2 ^ Nat.clog 2 (16 * N / r + 1) * 2) := Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast h3

section StageSafe

variable (f : α → β) (D₀ : Finset α) (N : ℕ)

/-- The number of colliding pairs of the initial domain. -/
noncomputable def Kc : ℕ := (collPairs D₀ f).card

/-- The invariant at the start of stage `i`. -/
def StageInv (i : ℕ) (y : St α β) : Prop :=
  SatInv f D₀ y ∧ (y.fin = false → N ≤ 2 * y.D.card ∧ (i = 0 ∨ 2 ^ i ≤ 96000 * Kc f D₀)) ∧
    (0 < i → (N < 12 ∨ ¬ ((2 ^ (i - 1)) ^ 3 < N ^ 2)) → y.fin = true)

variable {f D₀ N}

theorem out_card_le {y : St α β} (h : SatInv f D₀ y) : y.out.card ≤ Kc f D₀ := by
  classical
  calc y.out.card ≤ (table D₀ f).card := Finset.card_le_card fun p hp => h.outT p hp
    _ ≤ (classes D₀ f).card := Finset.card_image_le
    _ ≤ Kc f D₀ := classes_card_le_collPairs D₀ f


/-- The number of queries of a stage. -/
noncomputable def stageCount (N i : ℕ) : ℕ := 2 + (2 * 2 ^ i) * (2 * Ist N (rN N i) + 4)

theorem stage_safe (hNeq : D₀.card = N) (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r) (i : ℕ) (y : St α β)
    (hy : StageInv f D₀ N i y) :
    SafeWithin (goodG f N (rN N)) (StageInv f D₀ N (i + 1)) (stage f N i y) (stageCount N i) := by
  by_cases hfin : y.fin = true
  · rw [stage, if_pos hfin]
    exact SafeWithin.pure y ⟨hy.1, fun h => by simp [hfin] at h, fun _ _ => hfin⟩ _
  · have hfin' : y.fin = false := by simpa using hfin
    rw [stage, if_neg hfin]
    by_cases hscan : N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2)
    · rw [if_pos hscan]
      refine SafeWithin.mono' (m := 0 + 1) ?_ (by unfold stageCount; omega)
      refine SafeWithin.query (GQ.read y.D) _ 0 fun T hT => ?_
      have hT' : T = table y.D f := hT
      subst hT'
      exact SafeWithin.pure _ ⟨satInv_scan hy.1, fun h => by simp at h, fun _ _ => rfl⟩ _
    · rw [if_neg hscan]
      have hN12 : 12 ≤ N := by omega
      have hlt : (2 ^ i) ^ 3 < N ^ 2 := by omega
      have hlt' := pow_lt_rpow hlt
      have hrN := rN_cast hN12 hlt'
      obtain ⟨hbig, -⟩ := hy.2.1 hfin'
      have hrg := rg_bounds (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (by exact_mod_cast hN12)
        (one_le_pow₀ (by norm_num)) hlt'
      have hr2 : 2 ≤ rN N i := by
        have := hrg.1; rw [← hrN] at this; exact_mod_cast this
      have hr4 : 4 * rN N i ≤ N := by
        have := hrg.2.1; rw [← hrN] at this
        have h4 : (4 * rN N i : ℝ) ≤ N := by linarith
        exact_mod_cast h4
      set F := (2 * 2 ^ i) * (2 * Ist N (rN N i) + 4) with hF
      have hcount : stageCount N i = (1 + F) + 1 := by unfold stageCount; omega
      rw [hcount]
      refine SafeWithin.query (GQ.test y.D i) _ (1 + F) fun ok hok => ?_
      cases ok with
      | false =>
        have hfail : 1 / 1500 < markedFrac f y.D (rN N i) := hok.2 rfl
        have hK : pairCount y.D f ≤ (Kc f D₀ : ℝ) := by
          have h1 := pairCount_mono hy.1.sub f
          rw [pairCount_eq_card D₀ f] at h1
          exact h1
        have hbig' : (N : ℝ) / 2 ≤ y.D.card := by
          have : (N : ℝ) ≤ 2 * y.D.card := by exact_mod_cast hbig
          linarith
        have hg := failed_test_bound (D := y.D) (f := f) (N := (N : ℝ)) (g := (2 : ℝ) ^ i)
          (K := (Kc f D₀ : ℝ)) (η := 1 / 1500) (r := rN N i) (by exact_mod_cast hN12)
          (one_le_pow₀ (by norm_num)) hlt' hbig' hrN hK (by norm_num) hfail
        have hnext := next_guess_bound (K := (Kc f D₀ : ℝ)) (g := (2 : ℝ) ^ i) (Nat.cast_nonneg _) (Or.inl hg)
        have : 2 ^ (i + 1) ≤ 96000 * Kc f D₀ := by
          have h' : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ ((96000 * Kc f D₀ : ℕ) : ℝ) := by
            push_cast; rw [pow_succ]; linarith
          exact_mod_cast h'
        rw [if_neg (by simp)]
        exact SafeWithin.pure y ⟨hy.1, fun _ => ⟨hbig, Or.inr this⟩, fun _ h => absurd h hscan⟩ _
      | true =>
        have hmark : markedFrac f y.D (rN N i) ≤ 2 * (1 / 1500) := hok.1 rfl
        rw [if_pos rfl, show 1 + F = F + 1 by ring]
        refine SafeWithin.query (GQ.setup y.D i) _ F fun _ _ => ?_
        have hctx : Ctx f D₀ N (rN N i) (Ist N (rN N i)) y.D :=
          ⟨hN12, hNeq, hr2, hr4, Ist_spec (by omega), hy.1.sub, hbig, hmark, hna y.D hy.1.sub _⟩
        have hloop := findLoop_safe (rr := rN N) (i := i) hctx (2 * 2 ^ i) y (rN N i)
          ⟨hy.1, fun _ h => h, hbig, hfin', hr2, le_rfl, by omega⟩
        refine SafeWithin.imp' hloop fun z hz => ?_
        refine ⟨hz.1, fun hzf => ?_, fun _ h => absurd h hscan⟩
        obtain ⟨h1, h2⟩ := hz.2 hzf
        have h3 := out_card_le hz.1
        refine ⟨h1, Or.inr ?_⟩
        rw [pow_succ]
        omega

end StageSafe

end CollListG
