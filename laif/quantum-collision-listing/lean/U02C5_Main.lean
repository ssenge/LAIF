import U02C5_Cost

/-!
# Expected cost of `findLoop`, walk-cost corollary, non-vacuity, and failing cases

This module proves:
1. `findLoop_expTotal`: the expected cost plus terminal potential bound for `findLoop` by
   induction on `fuel`, accounting for walk search, preimage recovery, amortized walk rebuilds,
   domain-shrink scans, and the bad-answer branch.
2. `finds_main`: the main theorem proving `I_Finds`.
3. `findLoop_expCost_pot`: the telescoping potential form for multi-stage summation.
4. `finds_of_ctx`: specialization from `StageInv`, `Ctx`, `LoopInv`, and `GoodAnswers`.
5. `hwalk_of_finds` and `hwalk_guarded_of_finds`: walk-only cost bounds matching the `hwalk`
   hypothesis of `CollListMain.listing_cost`.
6. Non-vacuity on `f x = x / 2` over `range 8`, and two failing cases (dropping `GroverSpec`
   and dropping `s ≥ r / 2`).
-/

namespace U02C5

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

section MainInduction

variable {α β : Type} [DecidableEq α] [DecidableEq β]

private theorem lawOut_query_pure {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (q : Q) (k : R q → Prog Q R σ) (a : R q)
    (hq : ans q = PMF.pure a) :
    lawOut ans (Prog.query q k) = lawOut ans (k a) := by
  rw [lawOut_query, hq, PMF.pure_bind]

private theorem expCost_query_pure {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (q : Q) (k : R q → Prog Q R σ) (a : R q)
    (hq : ans q = PMF.pure a) :
    expCost ans cost (Prog.query q k) = (cost q : ℝ≥0∞) + expCost ans cost (k a) := by
  rw [expCost_query, hq, tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro b hb; rw [PMF.pure_apply_of_ne _ _ hb, zero_mul]

private theorem expTotal_query_pure {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : σ → ℝ≥0∞)
    (q : Q) (k : R q → Prog Q R σ) (a : R q)
    (hq : ans q = PMF.pure a) :
    expTotal ans cost φ (Prog.query q k) = (cost q : ℝ≥0∞) + expTotal ans cost φ (k a) := by
  rw [expTotal_query, hq, tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro b hb; rw [PMF.pure_apply_of_ne _ _ hb, zero_mul]

private theorem nat_sqrt_eq_of_sq {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : k ≤ Nat.sqrt n := by
    calc k = Nat.sqrt (k * k) := (Nat.sqrt_eq k).symm
      _ ≤ Nat.sqrt n := Nat.sqrt_le_sqrt h1
  have hsq : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  by_contra hne
  have hge : k + 1 ≤ Nat.sqrt n := by omega
  have : (k + 1) * (k + 1) ≤ Nat.sqrt n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hge hge
  omega

/-- Helper `CostLE` bound on the continuation after `searchP` inside one step of `findLoop`. -/
private theorem findLoop_cont_costLE (f : α → β) (P : Prm) (mT mC N i r I fuel : ℕ)
    (rr : ℕ → ℕ) (scanOn : Bool) (y : St α β) (s : ℕ) (hDN : y.D.card ≤ N) (hsr : s ≤ r)
    (o : Option (Finset α)) :
    CostLE (gcostGen f P mT mC rr scanOn)
      (match o with
        | none => Prog.pure { y with fin := true }
        | some X =>
          Prog.query (GQ.grover y.D (X.image f)) fun T =>
            if 2 * (y.D \ T.biUnion Prod.snd).card < N then
              scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
            else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
              Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
            else
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))
      ((fuel + 1) * stepMaxGen P mC N r (rr i) I scanOn) := by
  set M := stepMaxGen P mC N r (rr i) I scanOn with hM
  cases o with
  | none => exact CostLE.pure _ _
  | some X =>
    have hgr := grover_cost_le f P mT mC N rr scanOn y.D (X.image f) hDN
    set sc : ℕ := if scanOn then N else 0 with hsc_def
    have hM1 : (fuel + 1) * M = searchMax P mC r I + groverMax P N +
        max sc (P.C₁ * rr i) + fuel * M := by
      rw [hM, stepMaxGen, ← hsc_def]; ring
    refine CostLE.query (GQ.grover y.D (X.image f)) _ _ (by omega) fun T => ?_
    have hD' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
      (Finset.card_le_card Finset.sdiff_subset).trans hDN
    refine CostLE.mono _ ?_ (by omega : max sc (P.C₁ * rr i) + fuel * M ≤ _)
    split_ifs with hA hB
    · refine CostLE.query (GQ.read (y.D \ T.biUnion Prod.snd)) _ _ ?_ fun _ => CostLE.pure _ _
      show (if scanOn then (y.D \ T.biUnion Prod.snd).card else 0) ≤ max sc (P.C₁ * rr i) + fuel * M
      rw [hsc_def]
      split_ifs
      · exact le_trans (hD'.trans (le_max_left _ _)) (Nat.le_add_right _ _)
      · exact Nat.zero_le _
    · refine CostLE.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) _ _ ?_ fun _ => ?_
      · show P.C₁ * rr i ≤ max sc (P.C₁ * rr i) + fuel * M
        exact le_trans (le_max_right _ _) (Nat.le_add_right _ _)
      · show CostLE _ _ (max sc (P.C₁ * rr i) + fuel * M - P.C₁ * rr i)
        refine (findLoop_costLE f P mT mC N i r I rr scanOn fuel _ r hD' le_rfl).mono _ ?_
        rw [← hM]
        have : P.C₁ * rr i ≤ max sc (P.C₁ * rr i) := le_max_right _ _
        omega
    · exact (findLoop_costLE f P mT mC N i r I rr scanOn fuel _ (s - X.card) hD' (by omega)).mono _
        (Nat.le_add_left _ _)

/-- Helper `CostLE` bound on the continuation after `GQ.grover` inside one step of `findLoop`. -/
private theorem findLoop_grover_cont_costLE (f : α → β) (P : Prm) (mT mC N i r I fuel : ℕ)
    (rr : ℕ → ℕ) (scanOn : Bool) (y : St α β) (s : ℕ) (X : Finset α)
    (hDN : y.D.card ≤ N) (hsr : s ≤ r) (T : Finset (β × Finset α)) :
    CostLE (gcostGen f P mT mC rr scanOn)
      (if 2 * (y.D \ T.biUnion Prod.snd).card < N then
        scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
      else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
        Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
          findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
      else
        findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))
      ((fuel + 1) * stepMaxGen P mC N r (rr i) I scanOn) := by
  set M := stepMaxGen P mC N r (rr i) I scanOn with hM
  set sc : ℕ := if scanOn then N else 0 with hsc_def
  have hM1 : (fuel + 1) * M = searchMax P mC r I + groverMax P N +
      max sc (P.C₁ * rr i) + fuel * M := by
    rw [hM, stepMaxGen, ← hsc_def]; ring
  have hD' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
    (Finset.card_le_card Finset.sdiff_subset).trans hDN
  refine CostLE.mono _ ?_ (by omega : max sc (P.C₁ * rr i) + fuel * M ≤ _)
  split_ifs with hA hB
  · refine CostLE.query (GQ.read (y.D \ T.biUnion Prod.snd)) _ _ ?_ fun _ => CostLE.pure _ _
    show (if scanOn then (y.D \ T.biUnion Prod.snd).card else 0) ≤ max sc (P.C₁ * rr i) + fuel * M
    rw [hsc_def]
    split_ifs
    · exact le_trans (hD'.trans (le_max_left _ _)) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · refine CostLE.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) _ _ ?_ fun _ => ?_
    · show P.C₁ * rr i ≤ max sc (P.C₁ * rr i) + fuel * M
      exact le_trans (le_max_right _ _) (Nat.le_add_right _ _)
    · show CostLE _ _ (max sc (P.C₁ * rr i) + fuel * M - P.C₁ * rr i)
      refine (findLoop_costLE f P mT mC N i r I rr scanOn fuel _ r hD' le_rfl).mono _ ?_
      rw [← hM]
      have : P.C₁ * rr i ≤ max sc (P.C₁ * rr i) := le_max_right _ _
      omega
  · exact (findLoop_costLE f P mT mC N i r I rr scanOn fuel _ (s - X.card) hD' (by omega)).mono _
      (Nat.le_add_left _ _)

/-- Helper support monotonicity for the continuation after `GQ.grover`. -/
private theorem findLoop_grover_cont_support_sub (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i r I fuel : ℕ) (y : St α β) (s : ℕ) (X : Finset α)
    (T : Finset (β × Finset α)) (z : St α β)
    (hz : z ∈ (lawOut ans
      (if 2 * (y.D \ T.biUnion Prod.snd).card < N then
        scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
      else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
        Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
          findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
      else
        findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))).support) :
    z.D ⊆ y.D := by
  have hsub : y.D \ T.biUnion Prod.snd ⊆ y.D := Finset.sdiff_subset
  split_ifs at hz with hA hB
  · rw [scanP, lawOut_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨_, _, hz⟩ := hz
    simp [lawOut_pure, PMF.support_pure] at hz
    rw [hz]
    exact Finset.empty_subset _
  · rw [lawOut_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨_, _, hz⟩ := hz
    exact (findLoop_support_sub ans f N i r I fuel _ r z hz).trans hsub
  · exact (findLoop_support_sub ans f N i r I fuel _ (s - X.card) z hz).trans hsub

/-- Helper support monotonicity for the continuation after `searchP`. -/
private theorem findLoop_cont_support_sub (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i r I fuel : ℕ) (y : St α β) (s : ℕ) (o : Option (Finset α)) (z : St α β)
    (hz : z ∈ (lawOut ans
      (match o with
        | none => Prog.pure { y with fin := true }
        | some X =>
          Prog.query (GQ.grover y.D (X.image f)) fun T =>
            if 2 * (y.D \ T.biUnion Prod.snd).card < N then
              scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
            else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
              Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
            else
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))).support) :
    z.D ⊆ y.D := by
  cases o with
  | none =>
    simp [lawOut_pure, PMF.support_pure] at hz
    rw [hz]
  | some X =>
    rw [lawOut_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨T, _, hz⟩ := hz
    exact findLoop_grover_cont_support_sub ans f N i r I fuel y s X T z hz

/-- **Master induction for `findLoop`.** For any terminal potential weight `lam ∈ [0, 1]` and
scan switch `scanOn`, the expected cost of `findLoop` plus `lam` times the expected terminal
potential `remPot` is bounded by the walk budget on `min fuel (classes y.D f).card`, the
amortized setup and preimage-recovery terms, the optional scan bound, and the worst-case cost
weighted by the bad-answer mass `fuel * (2 * Ist N r + 2) * δ`. -/
theorem findLoop_expTotal {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N i r : ℕ} {δ : ℝ≥0∞}
    (scanOn : Bool) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hN4 : 4 ≤ N) (hNeq : D₀.card = N)
    (hr2 : 2 ≤ r) (hr4 : 4 * r ≤ N) (hrr : rr i = r)
    (hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i))
    (hSearch : I_Search f aL aG P rr mT mC N)
    (hBBHT : H_BBHT f aG P mT mC rr δ)
    (hans : GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ) :
    ∀ fuel (y : St α β) (s : ℕ),
      SatInv f D₀ y → N ≤ 2 * y.D.card → (scanOn = true → DomClean f D₀ y) →
      2 ≤ s → s ≤ r → r ≤ 2 * s →
      (∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2) →
      expTotal (ansG f aL aG rr mT mC) (gcostGen f P mT mC rr scanOn)
        (fun z => ENNReal.ofReal (lam * remPot f P N z.D))
        (findLoop f N i r (Ist N r) fuel y s) ≤
      ENNReal.ofReal (
        walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) +
        2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
        remPot f P N y.D +
        (if scanOn then 2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) else 0)) +
      (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) *
        (((fuel * stepMaxGen P mC N r (rr i) (Ist N r) scanOn : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (lam * remPot f P N y.D)) := by
  set ans := ansG f aL aG rr mT mC
  set cost := gcostGen f P mT mC rr scanOn
  set I := Ist N r
  set M := stepMaxGen P mC N r (rr i) I scanOn
  set φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (lam * remPot f P N z.D)
  set scanT : ℝ := if scanOn then 2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) else 0
  have hscanT0 : 0 ≤ scanT := by
    dsimp only [scanT]; split_ifs <;> positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hwc0 : 0 ≤ walkConst P mC := by unfold walkConst; positivity
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _ _ _ _ _ _
    rw [findLoop, expTotal_pure]
    have hrem0 := remPot_nonneg f P N y.D
    have hwb0 := walkBudget_nonneg hN0 hrgpos (min 0 (classes y.D f).card)
    have hle : lam * remPot f P N y.D ≤
        walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min 0 (classes y.D f).card) +
        2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT := by
      have h1 : lam * remPot f P N y.D ≤ remPot f P N y.D := by nlinarith
      have h2 : 0 ≤ walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min 0 (classes y.D f).card) :=
        mul_nonneg hwc0 hwb0
      have h3 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
      linarith
    exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
  | succ fuel ih =>
    intro y s hSat hbig hdom hs2 hsr hrs hmark
    have hDN : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hSat.sub
    set W_tot : ℝ≥0∞ := (((fuel + 1) * M : ℕ) : ℝ≥0∞) + ENNReal.ofReal (lam * remPot f P N y.D)
    have hφ_mono : ∀ z : St α β, z.D ⊆ y.D → φ z ≤ ENNReal.ofReal (lam * remPot f P N y.D) := by
      intro z hz
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (remPot_mono hz) hlam0)
    rw [findLoop]
    set k₁ : Option (Finset α) → GProg α β (St α β) := fun o =>
      match o with
      | none => Prog.pure { y with fin := true }
      | some X =>
        Prog.query (GQ.grover y.D (X.image f)) fun T =>
          if 2 * (y.D \ T.biUnion Prod.snd).card < N then
            scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
          else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
            Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
          else
            findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
    have hk₁_W : ∀ o ∈ (lawOut ans (searchP y.D s I)).support, expTotal ans cost φ (k₁ o) ≤ W_tot := by
      intro o _
      exact expTotal_le_of_costLE ans cost
        (findLoop_cont_costLE f P mT mC N i r I fuel rr scanOn y s hDN hsr o)
        (fun z hz => hφ_mono z (findLoop_cont_support_sub ans f N i r I fuel y s o z hz))
    have hbad_sp : (lawOut ans (searchP y.D s I)).toOuterMeasure {o | ¬ SearchPost f N y.D s I o} ≤
        ((1 + 2 * I : ℕ) : ℝ≥0∞) * δ :=
      searchP_fail_le hans y.D s I
    by_cases hL0 : (classes y.D f).card = 0
    · -- Case 1: no collision class remains in `y.D`.
      have hmin0 : min (fuel + 1) (classes y.D f).card = 0 := by rw [hL0]; simp
      have hrem0 : remPot f P N y.D = 0 := remPot_eq_zero_of_classes_empty hL0
      have hsplit := expTotal_bind_split ans cost φ (searchP y.D s I) k₁
        {o | SearchPost f N y.D s I o} 0 W_tot (fun o ho => by
          cases o with
          | none =>
            dsimp only [k₁]
            rw [expTotal_pure]
            change ENNReal.ofReal (lam * remPot f P N y.D) ≤ 0
            simp [hrem0]
          | some X =>
            exfalso
            have hX : Sound f y.D s X := ho.1 X rfl
            have hne : (X.image f).Nonempty := hX.2.1.1.image f
            have hcard : 0 < (classes y.D f).card :=
              Finset.card_pos.2 (hne.mono (X_classes hX))
            omega) hk₁_W
      have hsp_le : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) 0) := by
        have hcle := expCost_le_of_costLE ans cost
          (searchP_costLE f P mT mC r rr scanOn y.D s I hsr)
        refine hcle.trans ?_
        rw [← ENNReal.ofReal_natCast, walkBudget_zero, ← hrg]
        exact ENNReal.ofReal_le_ofReal (empty_search_cost_le P mC N r hr2 (by omega))
      have hsp_le' : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i)
            (min (fuel + 1) (classes y.D f).card) +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT) := by
        rw [hmin0]
        refine hsp_le.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
        have h2 := remPot_nonneg f P N y.D
        linarith
      have hbad_le : (lawOut ans (searchP y.D s I)).toOuterMeasure {o | SearchPost f N y.D s I o}ᶜ ≤
          (((fuel + 1) * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ := by
        refine hbad_sp.trans ?_
        have hnat : 1 + 2 * I ≤ (fuel + 1) * (2 * I + 2) := by
          have : 1 * (2 * I + 2) ≤ (fuel + 1) * (2 * I + 2) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact mul_le_mul' (Nat.cast_le.2 hnat) le_rfl
      refine hsplit.trans ?_
      rw [zero_add]
      exact add_le_add hsp_le' (mul_le_mul' hbad_le le_rfl)
    · -- Case 2: at least one collision class remains in `y.D`.
      have hL : 1 ≤ (classes y.D f).card := by omega
      set k := min (fuel + 1) (classes y.D f).card with hkdef
      have hk1 : 1 ≤ k := by omega
      have hkL : k ≤ (classes y.D f).card := Nat.min_le_right _ _
      have hk_eq : k = (k - 1) + 1 := by omega
      have hcert : CertApp f N y.D s I := by
        refine ⟨hs2, by omega, hDN, ?_, hmark y.D (fun _ h => h) hbig s hs2 hsr⟩
        have h1 : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hrs
        have h2 : (0 : ℝ) < (2 : ℝ) ^ I := by positivity
        have hI := Ist_spec (N := N) (by omega : 0 < r)
        nlinarith
      have hsp_cost : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (walkConst P mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) :=
        searchP_findRate_le hSearch hcert hL hr2 hsr hrs hk1 hkL
      set b₁ : ℝ≥0∞ :=
        ENNReal.ofReal (
          walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
          2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT) +
        (((fuel * (2 * I + 2) + 1 : ℕ) : ℝ≥0∞) * δ) * W_tot
      have hk₁_G : ∀ o ∈ ({o | SearchPost f N y.D s I o} : Set (Option (Finset α))),
          expTotal ans cost φ (k₁ o) ≤ b₁ := by
        intro o ho
        cases o with
        | none =>
          exfalso
          rcases ho.2 rfl with h0 | hnc
          · exact hL0 h0
          · exact hnc hcert
        | some X =>
          have hX : Sound f y.D s X := ho.1 X rfl
          set y' := stepState f y X with hy'
          have hSat' : SatInv f D₀ y' := stepState_inv hSat hX
          have hsub' : y'.D ⊆ y.D := fun x hx => (mem_stepD.1 hx).1
          have hL' : min fuel (classes y'.D f).card ≤ k - 1 := by
            have hlt : (classes y'.D f).card < (classes y.D f).card := by
              rw [hy']; exact stepState_classes_card_lt hX
            have h1 : min fuel (classes y'.D f).card ≤ fuel := Nat.min_le_left _ _
            have h2 : min fuel (classes y'.D f).card ≤ (classes y'.D f).card := Nat.min_le_right _ _
            by_cases hle : fuel + 1 ≤ (classes y.D f).card
            · rw [hkdef, min_eq_left hle]; omega
            · rw [hkdef, min_eq_right (by omega)]; omega
          have hwb_le : walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y'.D f).card) ≤
              walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) :=
            walkBudget_mono hN0 hrgpos hL'
          set U := X.image f with hU
          set k₂ : Finset (β × Finset α) → GProg α β (St α β) := fun T =>
            if 2 * (y.D \ T.biUnion Prod.snd).card < N then
              scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
            else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
              Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
            else
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
          set b₂ : ℝ≥0∞ :=
            ENNReal.ofReal (
              walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
              2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
              (3 * (P.B : ℝ) * groverPot f N y'.D + 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ)) +
              scanT) +
            (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W_tot
          have hk₂_W : ∀ T ∈ (ans (GQ.grover y.D U)).support, expTotal ans cost φ (k₂ T) ≤ W_tot := by
            intro T _
            exact expTotal_le_of_costLE ans cost
              (findLoop_grover_cont_costLE f P mT mC N i r I fuel rr scanOn y s X hDN hsr T)
              (fun z hz => hφ_mono z (findLoop_grover_cont_support_sub ans f N i r I fuel y s X T z hz))
          have hk₂_G : ∀ T ∈ ({T | T = groverAns y.D f U} : Set (Finset (β × Finset α))),
              expTotal ans cost φ (k₂ T) ≤ b₂ := by
            intro T hT
            have hTeq : T = groverAns y.D f U := hT
            subst hTeq
            have hrem'_le : remPot f P N y'.D ≤ remPot f P N y.D := remPot_mono hsub'
            have hW_le : (((fuel * M : ℕ) : ℝ≥0∞) + ENNReal.ofReal (lam * remPot f P N y'.D)) ≤ W_tot := by
              refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrem'_le hlam0))
              exact Nat.cast_le.2 (Nat.mul_le_mul_right M (Nat.le_succ fuel))
            have hmark' : ∀ D ⊆ y'.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2 :=
              fun D hD hDb s' hs'2 hs'r => hmark D (hD.trans hsub') hDb s' hs'2 hs'r
            have hdom' : scanOn = true → DomClean f D₀ y' :=
              fun hs => domClean_step hSat (hdom hs) hX
            dsimp only [k₂]
            by_cases hA : 2 * (y.D \ (groverAns y.D f U).biUnion Prod.snd).card < N
            · -- Branch A: domain dropped below N / 2, run classical scan and stop.
              simp only [hA, ↓reduceIte]
              have hsc_eval : expTotal ans cost φ
                  (scanP ⟨y.D \ (groverAns y.D f U).biUnion Prod.snd, y.out ∪ groverAns y.D f U, false⟩) =
                  (cost (GQ.read y'.D) : ℝ≥0∞) := by
                change expTotal ans cost φ (scanP y') = (cost (GQ.read y'.D) : ℝ≥0∞)
                rw [scanP, expTotal_query_pure ans cost φ (GQ.read y'.D) _ (table y'.D f) rfl]
                simp [expTotal_pure, φ, remPot_empty]
              rw [hsc_eval]
              have hsc_le : (cost (GQ.read y'.D) : ℝ≥0∞) ≤ ENNReal.ofReal scanT := by
                by_cases hsc : scanOn = true
                · rw [show cost (GQ.read y'.D) = y'.D.card by simp [cost, gcostGen, hsc]]
                  rw [← ENNReal.ofReal_natCast]
                  refine ENNReal.ofReal_le_ofReal ?_
                  simpa [scanT, hsc] using scan_step_le hN4 hNeq hSat'.sub (hdom' hsc) hA
                · simp [cost, gcostGen, hsc]
              refine hsc_le.trans ((ENNReal.ofReal_le_ofReal ?_).trans le_self_add)
              have h1 := mul_nonneg hwc0 (walkBudget_nonneg hN0 hrgpos (k - 1))
              have h2 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
              have h3 : 0 ≤ 3 * (P.B : ℝ) * groverPot f N y'.D :=
                mul_nonneg (by positivity) (groverPot_nonneg f N y'.D)
              have h4 : 0 ≤ 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ) := by positivity
              linarith
            · simp only [hA, ↓reduceIte]
              have hbig' : N ≤ 2 * y'.D.card := by
                change N ≤ 2 * (y.D \ (groverAns y.D f U).biUnion Prod.snd).card
                omega
              have hce_step : (X.card : ℝ) + (classElems y'.D f : ℝ) ≤ (classElems y.D f : ℝ) := by
                exact_mod_cast classElems_step hX
              by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
              · -- Branch B: subset shrunk below half or below 2, rebuild walk of size r.
                simp only [hB, ↓reduceIte]
                have hset_eval : expTotal ans cost φ
                    (Prog.query (GQ.setup (y.D \ (groverAns y.D f U).biUnion Prod.snd) i) fun _ =>
                      findLoop f N i r I fuel y' r) =
                    ((P.C₁ * r : ℕ) : ℝ≥0∞) + expTotal ans cost φ (findLoop f N i r I fuel y' r) := by
                  rw [expTotal_query_pure ans cost φ
                    (GQ.setup (y.D \ (groverAns y.D f U).biUnion Prod.snd) i) _ () rfl]
                  simp [cost, gcostGen, hrr]
                change expTotal ans cost φ
                  (Prog.query (GQ.setup (y.D \ (groverAns y.D f U).biUnion Prod.snd) i) fun _ =>
                    findLoop f N i r I fuel y' r) ≤ b₂
                rw [hset_eval]
                have hih := ih y' r hSat' hbig' hdom' hr2 le_rfl (by omega) hmark'
                refine (add_le_add le_rfl hih).trans ?_
                rw [← add_assoc]
                refine add_le_add ?_ (mul_le_mul' le_rfl hW_le)
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _)]
                · refine ENNReal.ofReal_le_ofReal ?_
                  have hshr := setup_shrink_le hr2 hX hsr hB
                  have hC1 : (0 : ℝ) ≤ P.C₁ := Nat.cast_nonneg _
                  have hsub0 : ((r - r : ℕ) : ℝ) = 0 := by simp
                  rw [hsub0, mul_zero, add_zero]
                  unfold remPot
                  push_cast
                  have hwb_m : walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y'.D f).card) ≤
                      walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) :=
                    mul_le_mul_of_nonneg_left hwb_le hwc0
                  have h1 : (P.C₁ : ℝ) * (r : ℝ) ≤
                      2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + 2 * (P.C₁ : ℝ) * (X.card : ℝ) := by
                    have := mul_le_mul_of_nonneg_left hshr hC1
                    linarith
                  have h2 : 2 * (P.C₁ : ℝ) * (X.card : ℝ) + 2 * (P.C₁ : ℝ) * (classElems y'.D f : ℝ) ≤
                      2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ) := by
                    have := mul_le_mul_of_nonneg_left hce_step (by linarith : (0 : ℝ) ≤ 2 * P.C₁)
                    linarith
                  linarith
                · have h1 := mul_nonneg hwc0 (walkBudget_nonneg hN0 hrgpos (min fuel (classes y'.D f).card))
                  have h2 := remPot_nonneg f P N y'.D
                  have h3 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - r : ℕ) : ℝ) := by positivity
                  linarith
              · -- Branch C: continue with reduced subset size `s - X.card`.
                simp only [hB, ↓reduceIte]
                have hs2' : 2 ≤ s - X.card := by omega
                have hrs' : r ≤ 2 * (s - X.card) := by omega
                change expTotal ans cost φ (findLoop f N i r I fuel y' (s - X.card)) ≤ b₂
                have hih := ih y' (s - X.card) hSat' hbig' hdom' hs2' (by omega) hrs' hmark'
                refine hih.trans (add_le_add ?_ (mul_le_mul' le_rfl hW_le))
                refine ENNReal.ofReal_le_ofReal ?_
                have hXs : X.card ≤ s := hX.2.2
                have hsub_nat : r - (s - X.card) = (r - s) + X.card := by omega
                have hsub_r : ((r - (s - X.card) : ℕ) : ℝ) = ((r - s : ℕ) : ℝ) + (X.card : ℝ) := by
                  rw [hsub_nat]; push_cast; rfl
                rw [hsub_r]
                unfold remPot
                have hC1 : (0 : ℝ) ≤ P.C₁ := Nat.cast_nonneg _
                have hwb_m : walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y'.D f).card) ≤
                    walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) :=
                  mul_le_mul_of_nonneg_left hwb_le hwc0
                have h2 : 2 * (P.C₁ : ℝ) * (X.card : ℝ) + 2 * (P.C₁ : ℝ) * (classElems y'.D f : ℝ) ≤
                    2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hce_step (by linarith : (0 : ℝ) ≤ 2 * P.C₁)
                  linarith
                linarith
          have hq_split := expTotal_query_split ans cost φ (GQ.grover y.D U) k₂
            {T | T = groverAns y.D f U} b₂ W_tot hk₂_G hk₂_W
          have hgr_cost : (cost (GQ.grover y.D U) : ℝ≥0∞) ≤
              ENNReal.ofReal (3 * (P.B : ℝ) * ∑ u ∈ U, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ))) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (grover_step_le (by omega) hDN hX)
          have hgr_bad : (ans (GQ.grover y.D U)).toOuterMeasure {T | T = groverAns y.D f U}ᶜ ≤ δ :=
            hBBHT.1 y.D U
          refine hq_split.trans ?_
          have hgr_sum_nonneg : 0 ≤ 3 * (P.B : ℝ) * ∑ u ∈ U, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          have hb₂_nonneg : 0 ≤ walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
              2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
              (3 * (P.B : ℝ) * groverPot f N y'.D + 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ)) +
              scanT := by
            have h1 := mul_nonneg hwc0 (walkBudget_nonneg hN0 hrgpos (k - 1))
            have h2 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
            have h3 : 0 ≤ 3 * (P.B : ℝ) * groverPot f N y'.D :=
              mul_nonneg (by positivity) (groverPot_nonneg f N y'.D)
            have h4 : 0 ≤ 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ) := by positivity
            linarith
          have hcomb_real :
              3 * (P.B : ℝ) * (∑ u ∈ U, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ))) +
              (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
                2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
                (3 * (P.B : ℝ) * groverPot f N y'.D + 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ)) +
                scanT) =
              walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
                2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT := by
            have hgp' := congrArg (fun t => 3 * (P.B : ℝ) * t) (groverPot_step (N := N) hX)
            rw [mul_add] at hgp'
            unfold remPot
            linarith
          have hbad_comb :
              (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W_tot + δ * W_tot =
              (((fuel * (2 * I + 2) + 1 : ℕ) : ℝ≥0∞) * δ) * W_tot := by
            push_cast
            ring
          calc (cost (GQ.grover y.D U) : ℝ≥0∞) +
                (b₂ + (ans (GQ.grover y.D U)).toOuterMeasure {T | T = groverAns y.D f U}ᶜ * W_tot)
              ≤ ENNReal.ofReal (3 * (P.B : ℝ) * ∑ u ∈ U, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ))) +
                (b₂ + δ * W_tot) :=
                add_le_add hgr_cost (add_le_add le_rfl (mul_le_mul' hgr_bad le_rfl))
            _ = (ENNReal.ofReal (3 * (P.B : ℝ) * ∑ u ∈ U, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ))) +
                  ENNReal.ofReal (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
                    2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
                    (3 * (P.B : ℝ) * groverPot f N y'.D + 2 * (P.C₁ : ℝ) * (classElems y.D f : ℝ)) +
                    scanT)) +
                ((((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W_tot + δ * W_tot) := by
                dsimp only [b₂]; ring
            _ = b₁ := by
                rw [← ENNReal.ofReal_add hgr_sum_nonneg hb₂_nonneg, hcomb_real, hbad_comb]
      have hsplit := expTotal_bind_split ans cost φ (searchP y.D s I) k₁
        {o | SearchPost f N y.D s I o} b₁ W_tot hk₁_G hk₁_W
      have hfr_nonneg : 0 ≤ walkConst P mC * findRate (N : ℝ) (r : ℝ) (k : ℝ) := by
        have : 0 ≤ findRate (N : ℝ) (r : ℝ) (k : ℝ) := by
          unfold findRate
          exact add_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
              (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
        exact mul_nonneg hwc0 this
      have hb₁_nonneg : 0 ≤ walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
          2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT := by
        have h1 := mul_nonneg hwc0 (walkBudget_nonneg hN0 hrgpos (k - 1))
        have h2 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
        have h3 := remPot_nonneg f P N y.D
        linarith
      have hwalk_comb :
          walkConst P mC * findRate (N : ℝ) (r : ℝ) (k : ℝ) +
          (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT) =
          walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) k +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT := by
        have hsucc := walkBudget_succ (N : ℝ) ((2 : ℝ) ^ i) (k - 1)
        have hk_real : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        rw [← hk_eq, hk_real, ← hrg] at hsucc
        rw [hsucc]
        ring
      have hbad_final :
          (((fuel * (2 * I + 2) + 1 : ℕ) : ℝ≥0∞) * δ) * W_tot +
          (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot =
          (((fuel + 1) * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ * W_tot := by
        have hnat : (fuel * (2 * I + 2) + 1) + (1 + 2 * I) = (fuel + 1) * (2 * I + 2) := by ring
        rw [← add_mul, ← add_mul, ← Nat.cast_add, hnat]
      calc expTotal ans cost φ ((searchP y.D s I).bind k₁)
          ≤ expCost ans cost (searchP y.D s I) +
              (b₁ + (lawOut ans (searchP y.D s I)).toOuterMeasure {o | SearchPost f N y.D s I o}ᶜ * W_tot) :=
            hsplit
        _ ≤ ENNReal.ofReal (walkConst P mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) +
              (b₁ + (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot) :=
            add_le_add hsp_cost (add_le_add le_rfl (mul_le_mul' hbad_sp le_rfl))
        _ = (ENNReal.ofReal (walkConst P mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) +
              ENNReal.ofReal (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
                2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT)) +
            ((((fuel * (2 * I + 2) + 1 : ℕ) : ℝ≥0∞) * δ) * W_tot +
              (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot) := by
            dsimp only [b₁]; ring
        _ = ENNReal.ofReal (
              walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) k +
              2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + remPot f P N y.D + scanT) +
            (((fuel + 1) * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ * W_tot := by
            rw [← ENNReal.ofReal_add hfr_nonneg hb₁_nonneg, hwalk_comb, hbad_final]

/-- **Main theorem (`I_Finds`).** Expected cost of `findLoop` under `I_Search`, `H_BBHT`, and
`GoodLoopAnswers`. -/
theorem finds_main {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N : ℕ} {δ : ℝ≥0∞}
    (hSearch : I_Search f aL aG P rr mT mC N)
    (hBBHT : H_BBHT f aG P mT mC rr δ)
    (hans : GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ) :
    I_Finds f D₀ aL aG P rr mT mC N δ := by
  intro i r fuel y s hN4 hNeq _ hr2 hr4 hrr hrg hStage hnf hdom hs2 hsr hrs hmark hfuel
  have hbig : N ≤ 2 * y.D.card := (hStage.2.1 hnf).1
  have hmain := findLoop_expTotal true 0 le_rfl zero_le_one hN4 hNeq hr2 hr4 hrr hrg
    hSearch hBBHT hans fuel y s hStage.1 hbig (fun _ => hdom) hs2 hsr hrs hmark
  simp only [zero_mul, ENNReal.ofReal_zero, add_zero, expTotal_zero, ite_true] at hmain
  refine hmain.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hwc0 : 0 ≤ walkConst P mC := by unfold walkConst; positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hmin : min fuel (classes y.D f).card ≤ min fuel (2 * 2 ^ i) := by
    rw [min_eq_left hfuel]; exact Nat.min_le_left _ _
  have hwb := walkBudget_mono (Nat.cast_nonneg N) hrgpos hmin
  have hmul := mul_le_mul_of_nonneg_left hwb hwc0
  linarith

/-- **Telescoping potential form of `findLoop_expTotal`.** Retains the expected remaining
potential `remPot` of the output state on the left-hand side so multi-stage summation
telescopes without repeating `remPot` across stages. -/
theorem findLoop_expCost_pot {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N i r fuel : ℕ} {δ : ℝ≥0∞} {y : St α β} {s : ℕ}
    (hN4 : 4 ≤ N) (hNeq : D₀.card = N)
    (hr2 : 2 ≤ r) (hr4 : 4 * r ≤ N) (hrr : rr i = r)
    (hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i))
    (hSearch : I_Search f aL aG P rr mT mC N)
    (hBBHT : H_BBHT f aG P mT mC rr δ)
    (hans : GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ)
    (hStage : StageInv f D₀ N i y) (hnf : y.fin = false) (hdom : DomClean f D₀ y)
    (hs2 : 2 ≤ s) (hsr : s ≤ r) (hrs : r ≤ 2 * s)
    (hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2)
    (hfuel : fuel ≤ 2 * 2 ^ i) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
      (findLoop f N i r (Ist N r) fuel y s) +
      ∑' z, lawOut (ansG f aL aG rr mT mC) (findLoop f N i r (Ist N r) fuel y s) z *
        ENNReal.ofReal (remPot f P N z.D) ≤
      ENNReal.ofReal (
        walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i)) +
        2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
        remPot f P N y.D +
        2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4)) +
      (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) *
        (((fuel * stepMax P mC N r (rr i) (Ist N r) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (remPot f P N y.D)) := by
  have hbig : N ≤ 2 * y.D.card := (hStage.2.1 hnf).1
  have hmain := findLoop_expTotal true 1 zero_le_one le_rfl hN4 hNeq hr2 hr4 hrr hrg
    hSearch hBBHT hans fuel y s hStage.1 hbig (fun _ => hdom) hs2 hsr hrs hmark
  simp only [one_mul, ite_true] at hmain
  refine hmain.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hwc0 : 0 ≤ walkConst P mC := by unfold walkConst; positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hmin : min fuel (classes y.D f).card ≤ min fuel (2 * 2 ^ i) := by
    rw [min_eq_left hfuel]; exact Nat.min_le_left _ _
  have hwb := walkBudget_mono (Nat.cast_nonneg N) hrgpos hmin
  have hmul := mul_le_mul_of_nonneg_left hwb hwc0
  linarith

/-- Specialization of `finds_main` to a stage context `Ctx` with `12 ≤ N` and `r = rN N i`. -/
theorem finds_of_ctx {f : α → β} {D₀ Dst : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i fuel : ℕ} {δ : ℝ≥0∞} {y : St α β} {s : ℕ}
    (hlt : (2 ^ i) ^ 3 < N ^ 2)
    (hctx : Ctx f D₀ N (rN N i) (Ist N (rN N i)) Dst)
    (hStage : StageInv f D₀ N i y)
    (hloop : LoopInv f D₀ N (rN N i) (Ist N (rN N i)) Dst y s)
    (hdom : DomClean f D₀ y)
    (hSearch : I_Search f aL aG P (rN N) mT mC N)
    (hBBHT : H_BBHT f aG P mT mC (rN N) δ)
    (hans : GoodAnswers (ansG f aL aG (rN N) mT mC) (goodG f N (rN N)) δ)
    (hfuel : fuel ≤ 2 * 2 ^ i) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
      (findLoop f N i (rN N i) (Ist N (rN N i)) fuel y s) ≤
      ENNReal.ofReal (
        walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i)) +
        2 * (P.C₁ : ℝ) * ((rN N i - s : ℕ) : ℝ) +
        remPot f P N y.D +
        2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4)) +
      (((fuel * (2 * Ist N (rN N i) + 2) : ℕ) : ℝ≥0∞) * δ) *
        ((fuel * stepMax P mC N (rN N i) (rN N i) (Ist N (rN N i)) : ℕ) : ℝ≥0∞) := by
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrg : ((rN N i : ℕ) : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hctx.hN hlt'
  have hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ rN N i → markedFrac f D s' ≤ 1 / 2 := by
    intro D hD hDb s' hs'2 hs'r
    have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast hctx.hN
    have hbig' : (N : ℝ) / 2 ≤ D.card := by
      have : (N : ℝ) ≤ 2 * D.card := by exact_mod_cast hDb
      linarith
    have hDstN : (Dst.card : ℝ) ≤ N := by
      have : Dst.card ≤ N := by rw [← hctx.hNeq]; exact Finset.card_le_card hctx.hDst
      exact_mod_cast this
    have h2r : 2 * rN N i ≤ Dst.card := by have := hctx.hDstN; have := hctx.hr4; omega
    have hs'D : s' ≤ D.card := by have := hctx.hr4; omega
    have hb := search_marked_bound (D := D) (D₀ := Dst) (f := f) (N := (N : ℝ)) (r := rN N i)
      (s := s') hN12 hbig' hDstN (hD.trans hloop.subD) h2r hs'2 hs'r hs'D hctx.hna hctx.hmark
    linarith
  exact finds_main hSearch hBBHT (goodLoopAnswers_of_goodAnswers hans)
    i (rN N i) fuel y s (by have := hctx.hN; omega) hctx.hNeq hlt hctx.hr2 hctx.hr4 rfl hrg
    hStage hloop.nf hdom hloop.hs2 hloop.hsr hloop.hrs hmark hfuel

end MainInduction

section WalkCorollary

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Walk-only expected cost of `findLoop` (charging only level and certification queries). -/
theorem findLoop_walk_expCost {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N i r fuel : ℕ} {δ : ℝ≥0∞} {y : St α β} {s : ℕ}
    (hN4 : 4 ≤ N) (hNeq : D₀.card = N)
    (hr2 : 2 ≤ r) (hr4 : 4 * r ≤ N) (hrr : rr i = r)
    (hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i))
    (hSearch : I_Search f aL aG P rr mT mC N)
    (hG : GroverSpec f aG δ)
    (hans : GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ)
    (hStage : StageInv f D₀ N i y) (hnf : y.fin = false)
    (hs2 : 2 ≤ s) (hsr : s ≤ r) (hrs : r ≤ 2 * s)
    (hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2)
    (hfuel : fuel ≤ 2 * 2 ^ i) :
    expCost (ansG f aL aG rr mT mC) (walkCost P mC)
      (findLoop f N i r (Ist N r) fuel y s) ≤
      ENNReal.ofReal (walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i))) +
      (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) *
        ((fuel * walkStepMax P mC r (Ist N r) : ℕ) : ℝ≥0∞) := by
  let P₀ : Prm := ⟨P.κ, 0, 0, 0⟩
  have hcost_eq : walkCost (α := α) (β := β) P mC = gcostGen f P₀ mT mC rr false := by
    funext q; cases q <;> simp [walkCost, gcostGen, P₀]
  have hSearch₀ : I_Search f aL aG P₀ rr mT mC N := by
    intro D s' I' hc hL
    have heq : expCost (ansG f aL aG rr mT mC) (gcost f P₀ mT mC rr) (searchP D s' I') =
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s' I') := by
      refine expCost_congr_onlyQ _ (searchP_onlySearch D s' I') fun q hq => ?_
      cases q <;> simp [IsSearchQ, gcost, gcostGen, P₀] at hq ⊢
    rw [heq]
    exact hSearch D s' I' hc hL
  have hBBHT₀ : H_BBHT f aG P₀ mT mC rr δ := ⟨hG, fun _ _ => le_rfl⟩
  have hbig : N ≤ 2 * y.D.card := (hStage.2.1 hnf).1
  have hmain := findLoop_expTotal (P := P₀) false 0 le_rfl zero_le_one hN4 hNeq hr2 hr4 hrr hrg
    hSearch₀ hBBHT₀ hans fuel y s hStage.1 hbig (fun h => by cases h) hs2 hsr hrs hmark
  rw [hcost_eq]
  have hwc_eq : walkConst P₀ mC = walkConst P mC := rfl
  have hstep_eq : stepMaxGen P₀ mC N r (rr i) (Ist N r) false = walkStepMax P mC r (Ist N r) := by
    simp [stepMaxGen, groverMax, walkStepMax, searchMax, P₀]
  have hrem0 : remPot f P₀ N y.D = 0 := by simp [remPot, P₀]
  have hC1 : P₀.C₁ = 0 := rfl
  simp only [hrem0, hwc_eq, hstep_eq, hC1, Nat.cast_zero, mul_zero, zero_mul, ENNReal.ofReal_zero,
    add_zero, expTotal_zero, Bool.false_eq_true, ↓reduceIte] at hmain
  refine hmain.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hwc0 : 0 ≤ walkConst P mC := by unfold walkConst; positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  exact mul_le_mul_of_nonneg_left (walkBudget_mono (Nat.cast_nonneg N) hrgpos (by omega)) hwc0

/-- **Corollary matching `CollListMain.listing_cost`'s `hwalk`.** When the bad-answer term is
at most `1`, the walk-only expected cost of `findLoop` is at most `(walkConst P mC + 1) * walkBudget`. -/
theorem hwalk_of_finds {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N i r fuel : ℕ} {δ : ℝ≥0∞} {y : St α β} {s : ℕ}
    (hN4 : 4 ≤ N) (hNeq : D₀.card = N)
    (hr2 : 2 ≤ r) (hr4 : 4 * r ≤ N) (hrr : rr i = r)
    (hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i))
    (hSearch : I_Search f aL aG P rr mT mC N)
    (hG : GroverSpec f aG δ)
    (hans : GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ)
    (hStage : StageInv f D₀ N i y) (hnf : y.fin = false)
    (hs2 : 2 ≤ s) (hsr : s ≤ r) (hrs : r ≤ 2 * s)
    (hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2)
    (hfuel : fuel ≤ 2 * 2 ^ i)
    (hbad1 : (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) *
      ((fuel * walkStepMax P mC r (Ist N r) : ℕ) : ℝ≥0∞) ≤ 1) :
    expCost (ansG f aL aG rr mT mC) (walkCost P mC)
      (findLoop f N i r (Ist N r) fuel y s) ≤
      ENNReal.ofReal ((walkConst P mC + 1) * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i))) := by
  have h1 := findLoop_walk_expCost hN4 hNeq hr2 hr4 hrr hrg hSearch hG hans hStage hnf
    hs2 hsr hrs hmark hfuel
  have hN4r : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hrg4 : rg (N : ℝ) ((2 : ℝ) ^ i) ≤ (N : ℝ) / 4 := by
    rw [← hrg]
    have : 4 * (r : ℝ) ≤ N := by exact_mod_cast hr4
    linarith
  have hone : (1 : ℝ) ≤ walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i)) :=
    one_le_walkBudget hN4r hrgpos hrg4 _
  have hwb0 : 0 ≤ walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i)) := by linarith
  have hwc0 : 0 ≤ walkConst P mC := by unfold walkConst; positivity
  refine h1.trans ?_
  refine (add_le_add le_rfl hbad1).trans ?_
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add (mul_nonneg hwc0 hwb0) zero_le_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul, one_mul]
  linarith

/-- Guarded stage walk program that runs `findLoop` on valid stage states and `Prog.pure`
otherwise, directly matching the universally quantified `hwalk` signature of
`CollListMain.listing_cost`. -/
noncomputable def guardedStageWalk (f : α → β) (D₀ : Finset α) (N : ℕ) (i : ℕ) (y : St α β) :
    GProg α β (St α β) := by
  classical
  exact if StageInv f D₀ N i y ∧ y.fin = false ∧
      (∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ rN N i → markedFrac f D s' ≤ 1 / 2)
    then findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
    else Prog.pure y

/-- Exact universal `hwalk` form required by `CollListMain.listing_cost` over stages `0, ..., I_max`. -/
theorem hwalk_guarded_of_finds {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N I_max : ℕ} {δ : ℝ≥0∞}
    (hN12 : 12 ≤ N) (hNeq : D₀.card = N)
    (hI : (2 : ℝ) ^ I_max < (N : ℝ) ^ ((2 : ℝ) / 3))
    (hSearch : I_Search f aL aG P (rN N) mT mC N)
    (hG : GroverSpec f aG δ)
    (hans : GoodLoopAnswers (ansG f aL aG (rN N) mT mC) (goodG f N (rN N)) δ)
    (hbad1 : ∀ i ≤ I_max,
      ((((2 * 2 ^ i) * (2 * Ist N (rN N i) + 2) : ℕ) : ℝ≥0∞) * δ) *
        (((2 * 2 ^ i) * walkStepMax P mC (rN N i) (Ist N (rN N i)) : ℕ) : ℝ≥0∞) ≤ 1) :
    ∀ i ≤ I_max, ∀ y : St α β,
      expCost (ansG f aL aG (rN N) mT mC) (walkCost P mC) (guardedStageWalk f D₀ N i y) ≤
        ENNReal.ofReal ((walkConst P mC + 1) * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) := by
  intro i hi y
  classical
  unfold guardedStageWalk
  split_ifs with hcond
  · obtain ⟨hStage, hnf, hmark⟩ := hcond
    have hiN : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans_lt hI
    have hrg : ((rN N i : ℕ) : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hN12 hiN
    have hbounds := rg_bounds (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (by exact_mod_cast hN12)
      (one_le_pow₀ (by norm_num)) hiN
    have hr2 : 2 ≤ rN N i := by
      have := hbounds.1; rw [← hrg] at this; exact_mod_cast this
    have hr4 : 4 * rN N i ≤ N := by
      have := hbounds.2.1; rw [← hrg] at this
      have : (4 : ℝ) * (rN N i : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hres := hwalk_of_finds (by omega : 4 ≤ N) hNeq hr2 hr4 rfl hrg hSearch hG hans
      hStage hnf hr2 le_rfl (by omega) hmark le_rfl (hbad1 i hi)
    simpa only [min_self] using hres
  · simp [expCost_pure]

end WalkCorollary

section NonVacuityAndFailing

/-- Concrete small function `x ↦ x / 2` with four disjoint pairs on `range 8`. -/
def fDiv2 (x : ℕ) : ℕ := x / 2

/-- Small domain `{0, 1, 2, 3, 4, 5, 6, 7}` of size `8`. -/
def D8 : Finset ℕ := Finset.range 8

/-- Extraction of the smallest remaining collision class of `fDiv2` in `D`. -/
def firstPair (D : Finset ℕ) : Option (Finset ℕ) :=
  if h : (classes D fDiv2).Nonempty then
    let u := (classes D fDiv2).min' h
    some {2 * u, 2 * u + 1}
  else none

/-- Deterministic level law returning the extraction of the first remaining class when `2 ≤ q.s`. -/
noncomputable def aLDiv2 (q : LQ ℕ) : PMF (Option (Finset ℕ)) :=
  if 2 ≤ q.s then PMF.pure (firstPair q.D) else PMF.pure none

/-- Deterministic exact preimage-recovery law. -/
noncomputable def aGDiv2 (D : Finset ℕ) (U : Finset ℕ) : PMF (Finset (ℕ × Finset ℕ)) :=
  PMF.pure (groverAns D fDiv2 U)

private theorem fDiv2_cls_sub (D : Finset ℕ) (u : ℕ) : cls D fDiv2 u ⊆ {2 * u, 2 * u + 1} := by
  intro x hx
  rw [mem_cls] at hx
  simp only [fDiv2, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  omega

private theorem fDiv2_cls_eq_of_mem_classes {D : Finset ℕ} {u : ℕ} (hu : u ∈ classes D fDiv2) :
    cls D fDiv2 u = {2 * u, 2 * u + 1} := by
  have hsub := fDiv2_cls_sub D u
  have h2 : 2 ≤ (cls D fDiv2 u).card := (mem_classes_iff.1 hu).2
  have hc2 : ({2 * u, 2 * u + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private theorem fDiv2_pair_sound {D : Finset ℕ} {s u : ℕ} (hs : 2 ≤ s) (hu : u ∈ classes D fDiv2) :
    Sound fDiv2 D s {2 * u, 2 * u + 1} := by
  have hcls := fDiv2_cls_eq_of_mem_classes hu
  refine ⟨?_, ⟨⟨2 * u, by simp⟩, ?_⟩, ?_⟩
  · rw [← hcls]; exact Finset.filter_subset _ _
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨2 * u + 1, by simp, by omega, by unfold fDiv2; omega⟩
    · exact ⟨2 * u, by simp, by omega, by unfold fDiv2; omega⟩
  · rw [Finset.card_pair (by omega)]; exact hs

theorem levelSound_D8 : LevelSound fDiv2 aLDiv2 := by
  intro q X hX
  unfold aLDiv2 at hX
  split_ifs at hX with hs
  · have hmem : some X ∈ (PMF.pure (firstPair q.D)).support := (PMF.mem_support_iff _ _).2 hX
    rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
    unfold firstPair at hmem
    by_cases hne : (classes q.D fDiv2).Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at hmem
      rw [hmem]
      exact fDiv2_pair_sound hs (Finset.min'_mem _ hne)
    · simp [hne] at hmem
  · simp [PMF.pure_apply] at hX

theorem groverSpec_D8 : GroverSpec fDiv2 aGDiv2 0 := by
  intro D U
  unfold aGDiv2
  rw [PMF.toOuterMeasure_pure_apply]
  simp

theorem hBBHT_D8 (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) :
    H_BBHT fDiv2 aGDiv2 P mT mC rr 0 :=
  ⟨groverSpec_D8, fun _ _ => le_rfl⟩

theorem stageInv_D8 : StageInv fDiv2 D8 8 0 (St.init D8) := by
  have hcard : D8.card = 8 := Finset.card_range 8
  rw [← hcard]
  exact stageInv_init fDiv2 D8

private theorem lawOut_searchP_of_pure {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))} {rr : ℕ → ℕ} {mT mC : ℕ}
    {D X : Finset α} {s n : ℕ} (h : aL ⟨D, s, 1⟩ = PMF.pure (some X)) :
    lawOut (ansG f aL aG rr mT mC) (searchP D s (n + 1)) = PMF.pure (some X) := by
  rw [searchP, lawOut_bind, searchLoop, embed,
    lawOut_query_pure (ansG f aL aG rr mT mC) (GQ.lvl ⟨D, s, 1⟩) _ (some X) h]
  simp only [embed, lawOut_pure, PMF.pure_bind]

private theorem expCost_searchP_of_pure {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))} {P : Prm} {rr : ℕ → ℕ} {mT mC : ℕ}
    {D X : Finset α} {s n : ℕ} (h : aL ⟨D, s, 1⟩ = PMF.pure (some X)) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s (n + 1)) =
      (levelCost P.κ ⟨D, s, 1⟩ : ℝ≥0∞) := by
  rw [searchP, expCost_bind]
  have h1 : expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
      (embed (searchLoop D s 1 (n + 1))) = (levelCost P.κ ⟨D, s, 1⟩ : ℝ≥0∞) := by
    rw [searchLoop, embed,
      expCost_query_pure (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (GQ.lvl ⟨D, s, 1⟩) _ (some X) h]
    simp only [embed, gcost, gcostGen, expCost_pure, add_zero]
  have h2 : lawOut (ansG f aL aG rr mT mC) (embed (searchLoop D s 1 (n + 1))) =
      PMF.pure (some X) := by
    rw [searchLoop, embed,
      lawOut_query_pure (ansG f aL aG rr mT mC) (GQ.lvl ⟨D, s, 1⟩) _ (some X) h]
    simp only [embed, lawOut_pure]
  rw [h1, h2]
  rw [tsum_eq_single (some X)]
  · rw [PMF.pure_apply_self, one_mul, expCost_pure, add_zero]
  · intro b hb; rw [PMF.pure_apply_of_ne _ _ hb, zero_mul]

theorem iSearch_D8 (aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ) :
    I_Search fDiv2 aLDiv2 aG P rr mT mC 8 := by
  intro D s I hcert hL
  obtain ⟨hs2, hsD, hDN, hI8, hε1⟩ := hcert
  have hI1 : 1 ≤ I := by
    by_contra h0
    have hI0 : I = 0 := by omega
    rw [hI0, pow_zero, mul_one] at hI8
    have hs8 : (s : ℝ) ≤ 8 := by exact_mod_cast hsD.trans hDN
    norm_num at hI8
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, I = n + 1 := ⟨I - 1, by omega⟩
  have hne : (classes D fDiv2).Nonempty := Finset.card_pos.1 (by omega)
  set u := (classes D fDiv2).min' hne
  have haL : aLDiv2 ⟨D, s, 1⟩ = PMF.pure (some {2 * u, 2 * u + 1}) := by
    simp [aLDiv2, hs2, firstPair, hne, u]
  rw [expCost_searchP_of_pure haL, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hε0 : 0 < markedFrac fDiv2 D s := by
    have hq := pairProb_ge hs2 hsD
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
    have hqp : 0 < pairProb D.card s := lt_of_lt_of_le (by positivity) hq
    have hl2 : min 1 (((classes D fDiv2).card : ℝ) * pairProb D.card s) / 2 ≤ markedFrac fDiv2 D s :=
      lemma2 (f := fDiv2) hs2 hsD hL
    have hL1 : (1 : ℝ) ≤ (classes D fDiv2).card := by exact_mod_cast hL
    have hminp : 0 < min 1 (((classes D fDiv2).card : ℝ) * pairProb D.card s) :=
      lt_min zero_lt_one (by positivity)
    linarith
  have hsqpos : 0 < Real.sqrt (markedFrac fDiv2 D s) := Real.sqrt_pos.2 hε0
  have hsq1 : Real.sqrt (markedFrac fDiv2 D s) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  rw [le_div_iff₀ hsqpos]
  unfold levelCost
  push_cast
  set c : ℝ := (P.κ : ℝ) * ((Nat.sqrt s : ℝ) + 1)
  have hc0 : 0 ≤ c := by positivity
  have hmC0 : (0 : ℝ) ≤ mC := Nat.cast_nonneg _
  have h1 : (P.κ : ℝ) * 2 * ((Nat.sqrt s : ℝ) + 1) = 2 * c := by dsimp only [c]; ring
  rw [h1]
  calc 2 * c * Real.sqrt (markedFrac fDiv2 D s)
      ≤ 2 * c * 1 := mul_le_mul_of_nonneg_left hsq1 (by linarith)
    _ = 2 * c := mul_one _
    _ ≤ (136 + 4 * (mC : ℝ)) * c := mul_le_mul_of_nonneg_right (by linarith) hc0

theorem goodLoopAnswers_D8 (rr : ℕ → ℕ) (mT mC : ℕ) (hmC : 1 ≤ mC) :
    GoodLoopAnswers (ansG fDiv2 aLDiv2 aGDiv2 rr mT mC) (goodG fDiv2 8 rr) 0 := by
  intro q hnotest
  cases q with
  | test D i => exact absurd rfl (hnotest D i)
  | lvl lq =>
    have : (aLDiv2 lq).toOuterMeasure {r | ¬ (∀ X, r = some X → Sound fDiv2 lq.D lq.s X)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro r hr hbad
      apply hbad
      intro X hX
      subst hX
      exact levelSound_D8 lq X ((PMF.mem_support_iff _ _).1 hr)
    exact this.le
  | setup D i =>
    show (PMF.pure ()).toOuterMeasure {r | ¬ True} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | grover D U => exact groverSpec_D8 D U
  | read D =>
    show (PMF.pure (table D fDiv2)).toOuterMeasure {T | ¬ T = table D fDiv2} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | cert D s i =>
    show (certLaw (aLDiv2 ⟨D, s, i⟩) mC).toOuterMeasure {r | ¬ goodG fDiv2 8 rr (GQ.cert D s i) r} ≤ 0
    by_cases hcond : 2 ≤ s ∧ (classes D fDiv2).Nonempty
    · obtain ⟨hs2, hne⟩ := hcond
      set u := (classes D fDiv2).min' hne
      have haL : aLDiv2 ⟨D, s, i⟩ = PMF.pure (some {2 * u, 2 * u + 1}) := by
        simp [aLDiv2, hs2, firstPair, hne, u]
      obtain ⟨m', rfl⟩ : ∃ m', mC = m' + 1 := ⟨mC - 1, by omega⟩
      have hcl : certLaw (aLDiv2 ⟨D, s, i⟩) (m' + 1) = PMF.pure (some {2 * u, 2 * u + 1}) := by
        simp [certLaw, haL]
      rw [hcl, PMF.toOuterMeasure_pure_apply]
      have hgd : goodG fDiv2 8 rr (GQ.cert D s i) (some {2 * u, 2 * u + 1}) := by
        refine ⟨fun X hX => ?_, fun h => by cases h⟩
        cases hX
        exact fDiv2_pair_sound hs2 (Finset.min'_mem _ hne)
      simp [hgd]
    · have haL : aLDiv2 ⟨D, s, i⟩ = PMF.pure none := by
        unfold aLDiv2 firstPair
        by_cases hs2 : 2 ≤ s
        · have hne : ¬ (classes D fDiv2).Nonempty := fun h => hcond ⟨hs2, h⟩
          simp [hs2, hne]
        · simp [hs2]
      have hcl : certLaw (aLDiv2 ⟨D, s, i⟩) mC = PMF.pure none := by
        rw [haL]
        have hcl_gen : ∀ m, certLaw (PMF.pure (none : Option (Finset ℕ))) m =
            PMF.pure (none : Option (Finset ℕ)) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => simp [certLaw, ih]
        exact hcl_gen mC
      rw [hcl, PMF.toOuterMeasure_pure_apply]
      have hgd : goodG fDiv2 8 rr (GQ.cert D s i) none := by
        constructor
        · intro _ h
          cases h
        · intro _
          by_cases hs2 : 2 ≤ s
          · left
            have hne : ¬ (classes D fDiv2).Nonempty := fun h => hcond ⟨hs2, h⟩
            exact Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
          · right
            intro hc
            exact hs2 hc.1
      simp [hgd]

theorem rg_8_1 : rg 8 1 = 2 := by
  unfold rg
  have hfl : (⌊(8 : ℝ) / 4⌋ : ℤ) = 2 := by
    rw [show (8 : ℝ) / 4 = ((2 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  have hsq : Real.sqrt 1 = 1 := Real.sqrt_one
  have hc2 : (⌈(8 : ℝ) / Real.sqrt 1⌉ : ℤ) = 8 := by
    rw [hsq, div_one, show (8 : ℝ) = ((8 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
  have h8 : (2 : ℝ) ≤ (8 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.one_rpow, mul_one]
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    have hrhs : ((8 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (8 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
        show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrhs]
    norm_num
  have hc1 : (2 : ℝ) ≤ ((⌈(8 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3)⌉ : ℤ) : ℝ) :=
    h8.trans (Int.le_ceil _)
  rw [hfl, hc2]
  push_cast
  exact min_eq_right (le_min hc1 (by norm_num))

theorem markedFrac_fDiv2_le_half :
    ∀ D ⊆ D8, 8 ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ 2 → markedFrac fDiv2 D s' ≤ 1 / 2 := by
  intro D _ hDbig s' hs'2 hs'r
  have hs'eq : s' = 2 := by omega
  subst hs'eq
  have hD4 : 4 ≤ D.card := by omega
  have hml := marked_le_pairs (D := D) fDiv2 (r := 2) le_rfl (by omega)
  have hpc : 2 * pairCount D fDiv2 ≤ (D.card : ℝ) := by
    have hnat : 2 * ∑ u ∈ D.image fDiv2, (cls D fDiv2 u).card.choose 2 ≤ D.card := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ D.image fDiv2, 2 * (cls D fDiv2 u).card.choose 2
          ≤ ∑ u ∈ D.image fDiv2, (cls D fDiv2 u).card := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle2 : (cls D fDiv2 u).card ≤ 2 :=
              (Finset.card_le_card (fDiv2_cls_sub D u)).trans (by rw [Finset.card_pair (by omega)])
            set c := (cls D fDiv2 u).card
            interval_cases c <;> decide
        _ = D.card := by
            simpa [cls] using (Finset.card_eq_sum_card_fiberwise (f := fDiv2) (s := D)
              (t := D.image fDiv2) (fun x hx => Finset.mem_image_of_mem fDiv2 hx)).symm
    unfold pairCount
    have hcast : ((2 * ∑ u ∈ D.image fDiv2, (cls D fDiv2 u).card.choose 2 : ℕ) : ℝ) ≤ (D.card : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hD1 : (3 : ℝ) ≤ (D.card : ℝ) - 1 := by
    have : (4 : ℝ) ≤ D.card := by exact_mod_cast hD4
    linarith
  have hD1pos : (0 : ℝ) < (D.card : ℝ) - 1 := by linarith
  have hpp : pairProb D.card 2 = 2 / ((D.card : ℝ) * ((D.card : ℝ) - 1)) := by
    unfold pairProb; norm_num
  calc markedFrac fDiv2 D 2 ≤ pairCount D fDiv2 * pairProb D.card 2 := hml
    _ ≤ ((D.card : ℝ) / 2) * (2 / ((D.card : ℝ) * ((D.card : ℝ) - 1))) := by
        rw [hpp]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / ((D.card : ℝ) - 1) := by
        rw [div_mul_div_comm, div_eq_div_iff (by positivity) hD1pos.ne']
        ring
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith

private theorem firstPair_D8 : firstPair D8 = some {0, 1} := by
  have hcl : classes D8 fDiv2 = {0, 1, 2, 3} := by decide
  have hne : (classes D8 fDiv2).Nonempty := by rw [hcl]; exact ⟨0, by simp⟩
  have hmin : (classes D8 fDiv2).min' hne = 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ 0 (by rw [hcl]; simp)
    · exact Nat.zero_le _
  simp [firstPair, hne, hmin]

/-- **Non-vacuity instance.** On `fDiv2 x = x / 2` over `range 8` with `aLDiv2`, `aGDiv2`,
`δ = 0`, `P = ⟨1, 1, 1, 1⟩`, `fuel = 1`: all hypotheses of `finds_main` hold, `findLoop` runs
one find with exact finite expected cost `13`, and the conclusion of `I_Finds` holds with a
finite upper bound. -/
theorem finds_instance :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let rr : ℕ → ℕ := fun _ => 2
    let y₀ : St ℕ ℕ := St.init D8
    StageInv fDiv2 D8 8 0 y₀ ∧ GroverSpec fDiv2 aGDiv2 0 ∧
    expCost (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
      (findLoop fDiv2 8 0 2 (Ist 8 2) 1 y₀ 2) = 13 ∧
    expCost (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
      (findLoop fDiv2 8 0 2 (Ist 8 2) 1 y₀ 2) ≤
      ENNReal.ofReal (
        walkConst P 1 * walkBudget 8 ((2 : ℝ) ^ 0) (min 1 (2 * 2 ^ 0)) +
        2 * (P.C₁ : ℝ) * ((2 - 2 : ℕ) : ℝ) +
        remPot fDiv2 P 8 y₀.D +
        2 * Real.sqrt 8 * (Kc fDiv2 D8 : ℝ) ^ ((3 : ℝ) / 4)) := by
  intro P rr y₀
  have hI : I_Finds fDiv2 D8 aLDiv2 aGDiv2 P rr 1 1 8 0 :=
    finds_main (iSearch_D8 aGDiv2 P rr 1 1) (hBBHT_D8 P 1 1 rr) (goodLoopAnswers_D8 rr 1 1 le_rfl)
  have hbound := hI 0 2 1 y₀ 2 (by norm_num) (Finset.card_range 8) (by norm_num)
    le_rfl (by norm_num) rfl (by simpa using rg_8_1.symm)
    stageInv_D8 rfl (domClean_init fDiv2 D8) le_rfl le_rfl (by norm_num)
    markedFrac_fDiv2_le_half (by norm_num)
  have haL1 : aLDiv2 ⟨D8, 2, 1⟩ = PMF.pure (some {0, 1}) := by
    simp [aLDiv2, firstPair_D8]
  have hcost : expCost (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
      (findLoop fDiv2 8 0 2 (Ist 8 2) 1 y₀ 2) = 13 := by
    rw [findLoop, expCost_bind]
    dsimp only [y₀, St.init]
    have hsp_c : expCost (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
        (searchP D8 2 (Ist 8 2)) = (levelCost 1 ⟨D8, 2, 1⟩ : ℝ≥0∞) :=
      expCost_searchP_of_pure (n := Nat.clog 2 (16 * 8 / 2 + 1)) haL1
    have hsp_l : lawOut (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (searchP D8 2 (Ist 8 2)) =
        PMF.pure (some {0, 1}) :=
      lawOut_searchP_of_pure (n := Nat.clog 2 (16 * 8 / 2 + 1)) haL1
    rw [hsp_c, hsp_l]
    rw [tsum_eq_single (some ({0, 1} : Finset ℕ))]
    · rw [PMF.pure_apply_self, one_mul]
      rw [expCost_query_pure (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
        (GQ.grover D8 (({0, 1} : Finset ℕ).image fDiv2)) _
        (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)) rfl]
      have hrem_card : (D8 \ (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)).biUnion Prod.snd).card = 6 := by
        have himg : ({0, 1} : Finset ℕ).image fDiv2 = {0} := by decide
        have hcls0 : cls D8 fDiv2 0 = {0, 1} := by decide
        have hbi : (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)).biUnion Prod.snd = {0, 1} := by
          rw [himg, groverAns, Finset.image_singleton, Finset.singleton_biUnion]
          exact hcls0
        rw [hbi]
        decide
      have hnotA : ¬ 2 * (D8 \ (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)).biUnion Prod.snd).card < 8 := by
        omega
      have hB : 2 - ({0, 1} : Finset ℕ).card < 2 ∨ 2 * (2 - ({0, 1} : Finset ℕ).card) < 2 := by
        left; decide
      simp only [hnotA, hB, ↓reduceIte]
      rw [expCost_query_pure (ansG fDiv2 aLDiv2 aGDiv2 rr 1 1) (gcost fDiv2 P 1 1 rr)
        (GQ.setup (D8 \ (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)).biUnion Prod.snd) 0)
        _ () rfl]
      simp only [findLoop, expCost_pure, add_zero]
      have hlvl : levelCost 1 ⟨D8, 2, 1⟩ = 4 := by
        unfold levelCost
        have hsq2 : Nat.sqrt 2 = 1 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
        rw [hsq2]; norm_num
      have hgr : gcost fDiv2 P 1 1 rr (GQ.grover D8 (({0, 1} : Finset ℕ).image fDiv2)) = 7 := by
        have himg : ({0, 1} : Finset ℕ).image fDiv2 = {0} := by decide
        have hD8c : D8.card = 8 := Finset.card_range 8
        have hcls0 : (cls D8 fDiv2 0).card = 2 := by decide
        have hsq16 : Nat.sqrt (8 * 2) = 4 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
        have hsq8 : Nat.sqrt 8 = 2 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
        simp [gcost, gcostGen, P, himg, hD8c, hcls0, hsq16, hsq8]
      have hset : gcost fDiv2 P 1 1 rr
          (GQ.setup (D8 \ (groverAns D8 fDiv2 (({0, 1} : Finset ℕ).image fDiv2)).biUnion Prod.snd) 0) = 2 := by
        simp [gcost, gcostGen, P, rr]
      rw [hlvl, hgr, hset]
      norm_num
    · intro o ho; rw [PMF.pure_apply_of_ne _ _ ho, zero_mul]
  exact ⟨stageInv_D8, groverSpec_D8, hcost, by simpa only [mul_zero, zero_mul, add_zero, Nat.cast_ofNat] using hbound⟩

/-! ### Failing case 1: dropping `GroverSpec` (`aG` returns the empty table) -/

/-- Function with a single colliding pair `{0, 1}` and all other elements distinct. -/
def fOnePair (x : ℕ) : ℕ := if x < 2 then 0 else x

/-- Level law returning `some {0, 1}` whenever `{0, 1} ⊆ q.D` and `2 ≤ q.s`. -/
noncomputable def aLOnePair (q : LQ ℕ) : PMF (Option (Finset ℕ)) :=
  if 2 ≤ q.s ∧ ({0, 1} : Finset ℕ) ⊆ q.D then PMF.pure (some {0, 1}) else PMF.pure none

/-- Defective preimage-recovery law that always returns the empty table `∅`. -/
noncomputable def aGEmpty (_ : Finset ℕ) (_ : Finset ℕ) : PMF (Finset (ℕ × Finset ℕ)) :=
  PMF.pure ∅

theorem groverSpec_empty_false : ¬ GroverSpec fOnePair aGEmpty 0 := by
  intro h
  have h1 := h D8 {0}
  unfold aGEmpty at h1
  rw [PMF.toOuterMeasure_pure_apply] at h1
  have hne : (∅ : Finset (ℕ × Finset ℕ)) ≠ groverAns D8 fOnePair {0} := by
    intro he
    have hm : (0, cls D8 fOnePair 0) ∈ groverAns D8 fOnePair {0} := by
      unfold groverAns; simp
    rw [← he] at hm
    simp at hm
  simp [hne] at h1

/-- **Failing case (dropping `GroverSpec`).** With `aGEmpty` returning `∅` on `D8` and `fOnePair`,
for `fuel = 2` and `P = ⟨0, 10, 0, 0⟩`:
1. `findLoop` leaves the domain unchanged and lists no classes (`lawOut = PMF.pure (St.init D8)`).
2. Its exact expected cost is `140`.
3. The good-answer (`δ = 0`) upper bound of `I_Finds` is `120 + 2 √8 < 126 < 140`, so the bound fails. -/
theorem findLoop_needs_grover :
    let P : Prm := ⟨0, 10, 0, 0⟩
    let rr : ℕ → ℕ := fun _ => 2
    let y₀ : St ℕ ℕ := St.init D8
    ¬ GroverSpec fOnePair aGEmpty 0 ∧
    lawOut (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (findLoop fOnePair 8 0 2 (Ist 8 2) 2 y₀ 2) = PMF.pure y₀ ∧
    expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (findLoop fOnePair 8 0 2 (Ist 8 2) 2 y₀ 2) = 140 ∧
    ¬ (expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (findLoop fOnePair 8 0 2 (Ist 8 2) 2 y₀ 2) ≤
      ENNReal.ofReal (
        walkConst P 1 * walkBudget 8 ((2 : ℝ) ^ 0) (min 2 (2 * 2 ^ 0)) +
        2 * (P.C₁ : ℝ) * ((2 - 2 : ℕ) : ℝ) +
        remPot fOnePair P 8 y₀.D +
        2 * Real.sqrt 8 * (Kc fOnePair D8 : ℝ) ^ ((3 : ℝ) / 4))) := by
  intro P rr y₀
  have hsub01 : ({0, 1} : Finset ℕ) ⊆ D8 := by decide
  have haL1 : aLOnePair ⟨D8, 2, 1⟩ = PMF.pure (some {0, 1}) := by
    simp [aLOnePair, hsub01]
  have hsp_l : lawOut (ansG fOnePair aLOnePair aGEmpty rr 1 1) (searchP D8 2 (Ist 8 2)) =
      PMF.pure (some {0, 1}) :=
    lawOut_searchP_of_pure (n := Nat.clog 2 (16 * 8 / 2 + 1)) haL1
  have hsp_c : expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (searchP D8 2 (Ist 8 2)) = 0 := by
    have hsp_c' : expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
        (searchP D8 2 (Ist 8 2)) = (levelCost P.κ ⟨D8, 2, 1⟩ : ℝ≥0∞) :=
      expCost_searchP_of_pure (n := Nat.clog 2 (16 * 8 / 2 + 1)) haL1
    rw [hsp_c']
    simp [levelCost, P]
  have hyD : y₀.D = D8 := rfl
  have hstep_law : ∀ n, lawOut (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (findLoop fOnePair 8 0 2 (Ist 8 2) (n + 1) y₀ 2) =
      lawOut (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (findLoop fOnePair 8 0 2 (Ist 8 2) n y₀ 2) := by
    intro n
    rw [findLoop, lawOut_bind, hyD, hsp_l, PMF.pure_bind]
    rw [lawOut_query_pure (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (GQ.grover D8 (({0, 1} : Finset ℕ).image fOnePair)) _ (∅ : Finset (ℕ × Finset ℕ)) rfl]
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.union_empty]
    have hD8c : D8.card = 8 := Finset.card_range 8
    have hnotA : ¬ 2 * D8.card < 8 := by omega
    have hB : 2 - ({0, 1} : Finset ℕ).card < 2 ∨ 2 * (2 - ({0, 1} : Finset ℕ).card) < 2 := by
      left; decide
    simp only [hnotA, hB, ↓reduceIte]
    exact lawOut_query_pure (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (GQ.setup D8 0) _ () rfl
  have hlaw2 : lawOut (ansG fOnePair aLOnePair aGEmpty rr 1 1)
      (findLoop fOnePair 8 0 2 (Ist 8 2) 2 y₀ 2) = PMF.pure y₀ := by
    rw [hstep_law 1, hstep_law 0, findLoop, lawOut_pure]
  have hgr70 : gcost fOnePair P 1 1 rr (GQ.grover D8 (({0, 1} : Finset ℕ).image fOnePair)) = 70 := by
    have himg : ({0, 1} : Finset ℕ).image fOnePair = {0} := by decide
    have hD8c : D8.card = 8 := Finset.card_range 8
    have hcls0 : (cls D8 fOnePair 0).card = 2 := by decide
    have hsq16 : Nat.sqrt (8 * 2) = 4 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
    have hsq8 : Nat.sqrt 8 = 2 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
    simp [gcost, gcostGen, P, himg, hD8c, hcls0, hsq16, hsq8]
  have hstep_cost : ∀ n, expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (findLoop fOnePair 8 0 2 (Ist 8 2) (n + 1) y₀ 2) =
      70 + expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (findLoop fOnePair 8 0 2 (Ist 8 2) n y₀ 2) := by
    intro n
    rw [findLoop, expCost_bind, hyD, hsp_c, zero_add, hsp_l]
    rw [tsum_eq_single (some ({0, 1} : Finset ℕ))]
    · rw [PMF.pure_apply_self, one_mul]
      rw [expCost_query_pure (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
        (GQ.grover D8 (({0, 1} : Finset ℕ).image fOnePair)) _ (∅ : Finset (ℕ × Finset ℕ)) rfl]
      simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.union_empty]
      have hD8c : D8.card = 8 := Finset.card_range 8
      have hnotA : ¬ 2 * D8.card < 8 := by omega
      have hB : 2 - ({0, 1} : Finset ℕ).card < 2 ∨ 2 * (2 - ({0, 1} : Finset ℕ).card) < 2 := by
        left; decide
      rw [hgr70]
      simp only [hnotA, hB, ↓reduceIte]
      have hsetup : ∀ (D : Finset ℕ) (k : GR ℕ ℕ (GQ.setup D 0) → GProg ℕ ℕ (St ℕ ℕ)),
          expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
            (Prog.query (GQ.setup D 0) k) =
          expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr) (k ()) := by
        intro D k
        rw [expCost_query_pure (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
          (GQ.setup D 0) k () rfl]
        simp [gcost, gcostGen, P]
      rw [hsetup]
      simp only [Nat.cast_ofNat, y₀, St.init]
    · intro o ho; rw [PMF.pure_apply_of_ne _ _ ho, zero_mul]
  have hcost2 : expCost (ansG fOnePair aLOnePair aGEmpty rr 1 1) (gcost fOnePair P 1 1 rr)
      (findLoop fOnePair 8 0 2 (Ist 8 2) 2 y₀ 2) = 140 := by
    rw [hstep_cost 1, hstep_cost 0, findLoop, expCost_pure]
    norm_num
  refine ⟨groverSpec_empty_false, hlaw2, hcost2, ?_⟩
  rw [hcost2]
  intro hle
  have hcl : classes D8 fOnePair = {0} := by decide
  have hcls0 : (cls D8 fOnePair 0).card = 2 := by decide
  have hKc : Kc fOnePair D8 = 1 := by
    unfold Kc
    rw [collPairs_card_classes, hcl]
    simp [hcls0]
  have hrem : remPot fOnePair P 8 y₀.D = 120 := by
    unfold remPot groverPot
    simp only [y₀, St.init, P, hcl, Finset.sum_singleton, hcls0]
    push_cast
    have hsq16 : Real.sqrt ((8 : ℝ) * 2) = 4 := by
      rw [show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq16]
    ring
  have hwc0 : walkConst P 1 = 0 := by simp [walkConst, P]
  rw [hwc0, zero_mul, zero_add, hrem, hKc] at hle
  have hsq8 : Real.sqrt 8 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h140 : ((140 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (120 + 2 * Real.sqrt 8) := by
    simpa [P, Real.one_rpow] using hle
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h140
  norm_num at h140
  linarith

/-! ### Failing case 2: dropping the lower bound `s ≥ r / 2` -/

theorem markedCount_fOnePair_10000 : markedCount (Finset.range 10000) fOnePair 2 = 1 := by
  unfold markedCount
  rw [Finset.card_eq_one]
  refine ⟨{0, 1}, ?_⟩
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hSc⟩, x, hx, y, hy, hxy, hfeq⟩
    have hlt : x < 2 ∧ y < 2 := by
      unfold fOnePair at hfeq
      split_ifs at hfeq with hx2 hy2 hy2
      · exact ⟨hx2, hy2⟩
      · omega
      · omega
      · exact absurd hfeq hxy
    have hsub1 : ({x, y} : Finset ℕ) ⊆ {0, 1} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> omega
    have hxy_eq : ({x, y} : Finset ℕ) = {0, 1} :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair hxy, Finset.card_pair (by decide)])
    have hsub2 : ({x, y} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hS_eq : ({x, y} : Finset ℕ) = S :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hxy, hSc])
    rw [← hS_eq, hxy_eq]
  · rintro rfl
    refine ⟨⟨fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with rfl | rfl <;> omega, by decide⟩, 0, by simp, 1, by simp, by decide, by decide⟩

theorem markedFrac_fOnePair_10000 :
    markedFrac fOnePair (Finset.range 10000) 2 = pairProb 10000 2 := by
  unfold markedFrac pairProb
  rw [markedCount_fOnePair_10000, Finset.card_range, Nat.choose_two_right]
  norm_num

/-- **Failing case (dropping `s ≥ r / 2`).** For `N = 10000`, `r = 100`, `s = 2` (so `s < r / 2`),
and `fOnePair` on `range 10000` (with `1` collision class and `markedFrac = 1 / 49995000`),
`findRate 10000 100 1 = 1010`, whereas `√2 / √ε > 9999 > 4040 = 4 * findRate 10000 100 1`
and `136 * (⌊√2⌋ + 1) / √ε > 1923040 > 1098880 = 1088 * findRate 10000 100 1`. -/
theorem findRate_needs_s_lower :
    let ε := markedFrac fOnePair (Finset.range 10000) 2
    2 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 100 ∧ 4 * 100 ≤ (10000 : ℕ) ∧ 2 * (2 : ℕ) < 100 ∧
    findRate 10000 100 1 = 1010 ∧
    4 * findRate 10000 100 1 < Real.sqrt 2 / Real.sqrt ε ∧
    1088 * findRate 10000 100 1 < 136 * ((Nat.sqrt 2 + 1 : ℕ) : ℝ) / Real.sqrt ε := by
  intro ε
  have hε : ε = 1 / 49995000 := by
    change markedFrac fOnePair (Finset.range 10000) 2 = _
    rw [markedFrac_fOnePair_10000]
    unfold pairProb
    norm_num
  have hfr : findRate 10000 100 1 = 1010 := by
    unfold findRate
    have h100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h100, Real.sqrt_one]
    norm_num
  have hsq_inv : Real.sqrt ε = 1 / Real.sqrt 49995000 := by
    rw [hε, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hbig1 : (7070 : ℝ) < Real.sqrt 49995000 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbig2 : (9999 : ℝ) < Real.sqrt (2 * 49995000) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, hfr, ?_, ?_⟩
  · rw [hfr, hsq_inv, one_div, div_inv_eq_mul, ← Real.sqrt_mul (by norm_num)]
    linarith
  · have hns : Nat.sqrt 2 = 1 := nat_sqrt_eq_of_sq (by norm_num) (by norm_num)
    rw [hfr, hns, hsq_inv, one_div, div_inv_eq_mul]
    push_cast
    linarith

end NonVacuityAndFailing

end U02C5
