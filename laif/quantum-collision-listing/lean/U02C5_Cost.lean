import U02C5_Iface

/-!
# Worst-case cost bounds, potential helpers, and split lemmas for `findLoop`

This module provides:
1. Total expected cost plus terminal potential (`expTotal`) and split lemmas for bind and query.
2. Query-restricted failure probability bounds (`lawOut_fail_le_onlyQ`, `searchP_fail_le`).
3. Explicit finite worst-case `CostLE` bounds for `searchP` and `findLoop`.
4. Monotonicity and step identities for collision classes, `groverPot`, `classElems`, `remPot`,
   `DomClean`, and the arithmetic of `walkBudget`, `Ist`, `restart_cost`, and `domain_scan`.
-/

namespace U02C5

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

section ProgramCost

variable {Q : Type} {R : Q → Type} {σ τ : Type}

/-- Expected query cost plus expected terminal potential `φ` of the output state. -/
noncomputable def expTotal (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (φ : σ → ℝ≥0∞) (p : Prog Q R σ) : ℝ≥0∞ :=
  expCost ans cost p + ∑' z, lawOut ans p z * φ z

theorem expTotal_zero (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (p : Prog Q R σ) :
    expTotal ans cost (fun _ => 0) p = expCost ans cost p := by
  simp [expTotal]

theorem expTotal_pure (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : σ → ℝ≥0∞) (a : σ) :
    expTotal ans cost φ (Prog.pure a) = φ a := by
  classical
  simp only [expTotal, expCost_pure, zero_add, lawOut_pure, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

theorem expTotal_query (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : σ → ℝ≥0∞)
    (q : Q) (k : R q → Prog Q R σ) :
    expTotal ans cost φ (Prog.query q k) =
      (cost q : ℝ≥0∞) + ∑' r, ans q r * expTotal ans cost φ (k r) := by
  classical
  unfold expTotal
  rw [expCost_query, lawOut_query]
  have h1 : ∑' r, ans q r * ((cost q : ℝ≥0∞) + expCost ans cost (k r)) =
      (cost q : ℝ≥0∞) + ∑' r, ans q r * expCost ans cost (k r) := by
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 : ∑' z, ((ans q).bind fun r => lawOut ans (k r)) z * φ z =
      ∑' r, ans q r * ∑' z, lawOut ans (k r) z * φ z := by
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun r => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    ring
  rw [h1, h2, add_assoc, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun r => ?_
  rw [← mul_add]

theorem expTotal_bind (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : τ → ℝ≥0∞)
    (p : Prog Q R σ) (k : σ → Prog Q R τ) :
    expTotal ans cost φ (p.bind k) =
      expCost ans cost p + ∑' y, lawOut ans p y * expTotal ans cost φ (k y) := by
  classical
  unfold expTotal
  rw [expCost_bind, lawOut_bind, add_assoc]
  congr 1
  have h2 : ∑' z, ((lawOut ans p).bind fun y => lawOut ans (k y)) z * φ z =
      ∑' y, lawOut ans p y * ∑' z, lawOut ans (k y) z * φ z := by
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    ring
  rw [h2, ← ENNReal.tsum_add]
  refine tsum_congr fun y => ?_
  rw [← mul_add]

/-- Splitting a composition into a good output set `G` and the remaining mass. -/
theorem expTotal_bind_split (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : τ → ℝ≥0∞)
    (p : Prog Q R σ) (k : σ → Prog Q R τ) (G : Set σ) (b W : ℝ≥0∞)
    (hG : ∀ y ∈ G, expTotal ans cost φ (k y) ≤ b)
    (hW : ∀ y ∈ (lawOut ans p).support, expTotal ans cost φ (k y) ≤ W) :
    expTotal ans cost φ (p.bind k) ≤
      expCost ans cost p + (b + (lawOut ans p).toOuterMeasure Gᶜ * W) := by
  classical
  rw [expTotal_bind]
  refine add_le_add le_rfl ?_
  have h1 : ∀ y, lawOut ans p y * expTotal ans cost φ (k y) ≤
      lawOut ans p y * b + Set.indicator Gᶜ (fun y => lawOut ans p y * W) y := by
    intro y
    by_cases hy : y ∈ G
    · simp only [Set.indicator_of_notMem (show y ∉ Gᶜ from fun h => h hy), add_zero]
      exact mul_le_mul' le_rfl (hG y hy)
    · simp only [Set.indicator_of_mem (show y ∈ Gᶜ from hy)]
      by_cases hs : y ∈ (lawOut ans p).support
      · exact le_add_left (mul_le_mul' le_rfl (hW y hs))
      · have h0 : lawOut ans p y = 0 := by simpa [PMF.mem_support_iff] using hs
        simp [h0]
  calc ∑' y, lawOut ans p y * expTotal ans cost φ (k y)
      ≤ ∑' y, (lawOut ans p y * b + Set.indicator Gᶜ (fun y => lawOut ans p y * W) y) :=
        ENNReal.tsum_le_tsum h1
    _ = b + (lawOut ans p).toOuterMeasure Gᶜ * W := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ Gᶜ <;> simp [Set.indicator, hy]

/-- Splitting a single query into good answers `G` and the remaining mass. -/
theorem expTotal_query_split (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : τ → ℝ≥0∞)
    (q : Q) (k : R q → Prog Q R τ) (G : Set (R q)) (b W : ℝ≥0∞)
    (hG : ∀ r ∈ G, expTotal ans cost φ (k r) ≤ b)
    (hW : ∀ r ∈ (ans q).support, expTotal ans cost φ (k r) ≤ W) :
    expTotal ans cost φ (Prog.query q k) ≤
      (cost q : ℝ≥0∞) + (b + (ans q).toOuterMeasure Gᶜ * W) := by
  classical
  rw [expTotal_query]
  refine add_le_add le_rfl ?_
  have h1 : ∀ r, ans q r * expTotal ans cost φ (k r) ≤
      ans q r * b + Set.indicator Gᶜ (fun r => ans q r * W) r := by
    intro r
    by_cases hr : r ∈ G
    · simp only [Set.indicator_of_notMem (show r ∉ Gᶜ from fun h => h hr), add_zero]
      exact mul_le_mul' le_rfl (hG r hr)
    · simp only [Set.indicator_of_mem (show r ∈ Gᶜ from hr)]
      by_cases hs : r ∈ (ans q).support
      · exact le_add_left (mul_le_mul' le_rfl (hW r hs))
      · have h0 : ans q r = 0 := by simpa [PMF.mem_support_iff] using hs
        simp [h0]
  calc ∑' r, ans q r * expTotal ans cost φ (k r)
      ≤ ∑' r, (ans q r * b + Set.indicator Gᶜ (fun r => ans q r * W) r) :=
        ENNReal.tsum_le_tsum h1
    _ = b + (ans q).toOuterMeasure Gᶜ * W := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun r => ?_
        by_cases hr : r ∈ Gᶜ <;> simp [Set.indicator, hr]

/-- Bounding `expTotal` from a worst-case `CostLE` bound and a support bound on `φ`. -/
theorem expTotal_le_of_costLE (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    {p : Prog Q R σ} {n : ℕ} {φ : σ → ℝ≥0∞} {B : ℝ≥0∞}
    (hc : CostLE cost p n) (hφ : ∀ z ∈ (lawOut ans p).support, φ z ≤ B) :
    expTotal ans cost φ p ≤ (n : ℝ≥0∞) + B := by
  unfold expTotal
  refine add_le_add (expCost_le_of_costLE ans cost hc) ?_
  calc ∑' z, lawOut ans p z * φ z
      ≤ ∑' z, lawOut ans p z * B := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ (lawOut ans p).support
        · exact mul_le_mul' le_rfl (hφ z hz)
        · have h0 : lawOut ans p z = 0 := by simpa [PMF.mem_support_iff] using hz
          simp [h0]
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Every query made by a program satisfies the predicate `PQ`. -/
def OnlyQ (PQ : Q → Prop) : Prog Q R σ → Prop
  | Prog.pure _ => True
  | Prog.query q k => PQ q ∧ ∀ r, OnlyQ PQ (k r)

theorem onlyQ_bind {PQ : Q → Prop} {p : Prog Q R σ} {k : σ → Prog Q R τ}
    (hp : OnlyQ PQ p) (hk : ∀ y, OnlyQ PQ (k y)) : OnlyQ PQ (p.bind k) := by
  induction p with
  | pure a => exact hk a
  | query q c ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩

theorem expCost_congr_onlyQ {PQ : Q → Prop} (ans : (q : Q) → PMF (R q)) {c₁ c₂ : Q → ℕ}
    {p : Prog Q R σ} (hp : OnlyQ PQ p) (hc : ∀ q, PQ q → c₁ q = c₂ q) :
    expCost ans c₁ p = expCost ans c₂ p := by
  induction p with
  | pure a => simp [expCost_pure]
  | query q k ih =>
    rw [expCost_query, expCost_query]
    refine tsum_congr fun r => ?_
    rw [hc q hp.1, ih r (hp.2 r)]

/-- Failure probability bound using only the queries that actually appear in `p`. -/
theorem lawOut_fail_le_onlyQ {PQ : Q → Prop} {good : (q : Q) → R q → Prop}
    {Post : σ → Prop} {δ : ℝ≥0∞} (ans : (q : Q) → PMF (R q))
    (hans : ∀ q, PQ q → (ans q).toOuterMeasure {r | ¬ good q r} ≤ δ)
    {p : Prog Q R σ} {m : ℕ} (hs : SafeWithin good Post p m) (ho : OnlyQ PQ p) :
    (lawOut ans p).toOuterMeasure {x | ¬ Post x} ≤ m * δ := by
  induction hs with
  | pure a ha m =>
    simp [lawOut_pure, PMF.toOuterMeasure_pure_apply, ha]
  | query q k m hk ih =>
    classical
    obtain ⟨hq, hko⟩ := ho
    rw [lawOut_query, PMF.toOuterMeasure_bind_apply]
    have hsplit : ∀ r, (lawOut ans (k r)).toOuterMeasure {x | ¬ Post x} ≤
        (if good q r then (m : ℝ≥0∞) * δ else 1) := by
      intro r
      split_ifs with hg
      · exact ih r hg (hko r)
      · calc _ ≤ (lawOut ans (k r)).toOuterMeasure Set.univ :=
              PMF.toOuterMeasure_mono _ (by simp)
          _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    calc ∑' r, ans q r * (lawOut ans (k r)).toOuterMeasure {x | ¬ Post x}
        ≤ ∑' r, ans q r * (if good q r then (m : ℝ≥0∞) * δ else 1) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
      _ ≤ ∑' r, (ans q r * ((m : ℝ≥0∞) * δ) + ans q r * Set.indicator {r | ¬ good q r} 1 r) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hg : good q r <;> simp [hg]
      _ = (m : ℝ≥0∞) * δ + (ans q).toOuterMeasure {r | ¬ good q r} := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun r => ?_
          by_cases hg : good q r <;> simp [hg, Set.indicator]
      _ ≤ (m : ℝ≥0∞) * δ + δ := by gcongr; exact hans q hq
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

end ProgramCost

section WorstCase

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Queries made by `searchP`: only level and certification queries. -/
def IsSearchQ : GQ α β → Prop
  | .lvl _ => True
  | .cert _ _ _ => True
  | _ => False

omit [DecidableEq α] [DecidableEq β] in
theorem embed_onlySearch {γ : Type} (p : Prog (LQ α) (LR α) γ) :
    OnlyQ (IsSearchQ (α := α) (β := β)) (embed p) := by
  induction p with
  | pure _ => trivial
  | query q k ih => exact ⟨trivial, fun r => ih r⟩

omit [DecidableEq α] [DecidableEq β] in
theorem searchP_onlySearch (D : Finset α) (s I : ℕ) :
    OnlyQ (IsSearchQ (α := α) (β := β)) (searchP D s I) := by
  refine onlyQ_bind (embed_onlySearch _) fun o => ?_
  cases o with
  | some _ => trivial
  | none => exact ⟨trivial, fun _ => trivial⟩

omit [DecidableEq α] in
theorem searchP_expCost_gcostGen (f : α → β) (ans : (q : GQ α β) → PMF (GR α β q))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (scanOn : Bool) (D : Finset α) (s I : ℕ) :
    expCost ans (gcostGen f P mT mC rr scanOn) (searchP D s I) =
      expCost ans (gcost f P mT mC rr) (searchP D s I) := by
  refine expCost_congr_onlyQ ans (searchP_onlySearch D s I) fun q hq => ?_
  cases q <;> simp [IsSearchQ, gcost, gcostGen] at hq ⊢

omit [DecidableEq α] in
theorem searchP_expCost_walkCost (f : α → β) (ans : (q : GQ α β) → PMF (GR α β q))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (D : Finset α) (s I : ℕ) :
    expCost ans (walkCost P mC) (searchP D s I) =
      expCost ans (gcost f P mT mC rr) (searchP D s I) := by
  refine expCost_congr_onlyQ ans (searchP_onlySearch D s I) fun q hq => ?_
  cases q <;> simp [IsSearchQ, gcost, gcostGen, walkCost] at hq ⊢

omit [DecidableEq α] in
theorem walkCost_eq_gcostGen (f : α → β) (P : Prm) (mC : ℕ) :
    walkCost (α := α) (β := β) P mC =
      gcostGen f ⟨P.κ, 0, 0, 0⟩ 0 mC (fun _ => 0) false := by
  funext q
  cases q <;> simp [walkCost, gcostGen]

omit [DecidableEq α] [DecidableEq β] in
theorem goodLoopAnswers_of_goodAnswers {ans : (q : GQ α β) → PMF (GR α β q)}
    {good : (q : GQ α β) → GR α β q → Prop} {δ : ℝ≥0∞}
    (h : GoodAnswers ans good δ) : GoodLoopAnswers ans good δ :=
  fun q _ => h q

theorem searchP_fail_le {f : α → β} {N : ℕ} {rr : ℕ → ℕ} {δ : ℝ≥0∞}
    {ans : (q : GQ α β) → PMF (GR α β q)}
    (hans : GoodLoopAnswers ans (goodG f N rr) δ) (D : Finset α) (s I : ℕ) :
    (lawOut ans (searchP D s I)).toOuterMeasure {o | ¬ SearchPost f N D s I o} ≤
      ((1 + 2 * I : ℕ) : ℝ≥0∞) * δ := by
  have hno : ∀ q : GQ α β, IsSearchQ q → ∀ D' i', q ≠ GQ.test D' i' := by
    intro q hq D' i' heq
    subst heq
    exact hq
  exact lawOut_fail_le_onlyQ ans (fun q hq => hans q (hno q hq))
    (searchP_safe (f := f) (N := N) (rr := rr) D s I) (searchP_onlySearch D s I)

omit [DecidableEq α] in
theorem embed_searchLoop_costLE (f : α → β) (P : Prm) (mT mC r : ℕ) (rr : ℕ → ℕ)
    (scanOn : Bool) (D : Finset α) (s : ℕ) (hsr : s ≤ r) :
    ∀ fuel k, CostLE (gcostGen f P mT mC rr scanOn) (embed (searchLoop D s k fuel))
      (2 * P.κ * (2 ^ (k + fuel) - 2 ^ k) * (Nat.sqrt r + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    exact CostLE.pure none _
  | succ fuel ih =>
    intro k
    have hsq : Nat.sqrt s ≤ Nat.sqrt r := Nat.sqrt_le_sqrt hsr
    have hpow1 : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + fuel) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hpow3 : 2 ^ (k + (fuel + 1)) = 2 ^ (k + 1 + fuel) := by congr 1; omega
    have hgeom : 2 * 2 ^ k + 2 * (2 ^ (k + 1 + fuel) - 2 ^ (k + 1)) =
        2 * (2 ^ (k + (fuel + 1)) - 2 ^ k) := by rw [hpow3]; omega
    set c : ℕ := P.κ * (Nat.sqrt r + 1) with hc
    have hstep_le : levelCost P.κ ⟨D, s, k⟩ ≤ 2 ^ k * c := by
      unfold levelCost
      have h1 : P.κ * 2 ^ k * (Nat.sqrt s + 1) ≤ P.κ * 2 ^ k * (Nat.sqrt r + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc P.κ * 2 ^ k * (Nat.sqrt s + 1) ≤ P.κ * 2 ^ k * (Nat.sqrt r + 1) := h1
        _ = 2 ^ k * c := by rw [hc]; ring
    have htot : 2 * P.κ * (2 ^ (k + (fuel + 1)) - 2 ^ k) * (Nat.sqrt r + 1) =
        2 ^ k * c + (2 ^ k * c + 2 * P.κ * (2 ^ (k + 1 + fuel) - 2 ^ (k + 1)) * (Nat.sqrt r + 1)) := by
      have : 2 * P.κ * (2 ^ (k + (fuel + 1)) - 2 ^ k) * (Nat.sqrt r + 1) =
          (2 * (2 ^ (k + (fuel + 1)) - 2 ^ k)) * c := by rw [hc]; ring
      rw [this, ← hgeom, add_mul, hc]
      ring
    have hcost : gcostGen f P mT mC rr scanOn (GQ.lvl ⟨D, s, k⟩) = levelCost P.κ ⟨D, s, k⟩ := rfl
    simp only [searchLoop, embed]
    refine CostLE.query (GQ.lvl ⟨D, s, k⟩) _ _ (by rw [hcost]; omega) fun r1 => ?_
    cases r1 with
    | some X => exact CostLE.pure (some X) _
    | none =>
      refine CostLE.query (GQ.lvl ⟨D, s, k⟩) _ _ (by rw [hcost]; omega) fun r2 => ?_
      cases r2 with
      | some X => exact CostLE.pure (some X) _
      | none =>
        refine (ih (k + 1)).mono _ ?_
        rw [hcost]
        omega

omit [DecidableEq α] in
theorem searchP_costLE (f : α → β) (P : Prm) (mT mC r : ℕ) (rr : ℕ → ℕ)
    (scanOn : Bool) (D : Finset α) (s I : ℕ) (hsr : s ≤ r) :
    CostLE (gcostGen f P mT mC rr scanOn) (searchP D s I) (searchMax P mC r I) := by
  have h1 := embed_searchLoop_costLE f P mT mC r rr scanOn D s hsr I 1
  have h2 : 2 * P.κ * (2 ^ (1 + I) - 2 ^ 1) * (Nat.sqrt r + 1) ≤
      4 * (P.κ * 2 ^ I * (Nat.sqrt r + 1)) := by
    have hp : 2 ^ (1 + I) - 2 ^ 1 ≤ 2 * 2 ^ I := by
      have : 2 ^ (1 + I) = 2 * 2 ^ I := by rw [add_comm, pow_succ]; ring
      omega
    calc 2 * P.κ * (2 ^ (1 + I) - 2 ^ 1) * (Nat.sqrt r + 1)
        ≤ 2 * P.κ * (2 * 2 ^ I) * (Nat.sqrt r + 1) := by gcongr
      _ = 4 * (P.κ * 2 ^ I * (Nat.sqrt r + 1)) := by ring
  have hcert : ∀ o : Option (Finset α),
      CostLE (gcostGen f P mT mC rr scanOn)
        ((match o with
          | some X => Prog.pure (some X)
          | none => Prog.query (GQ.cert D s I) fun r' => Prog.pure r') : GProg α β (Option (Finset α)))
        (mC * (P.κ * 2 ^ I * (Nat.sqrt r + 1))) := by
    intro o
    cases o with
    | some X => exact CostLE.pure (some X) _
    | none =>
      refine CostLE.query (GQ.cert D s I) _ _ ?_ fun _ => CostLE.pure _ _
      show mC * levelCost P.κ ⟨D, s, I⟩ ≤ mC * (P.κ * 2 ^ I * (Nat.sqrt r + 1))
      unfold levelCost
      have hsq : Nat.sqrt s ≤ Nat.sqrt r := Nat.sqrt_le_sqrt hsr
      gcongr
  have hbind := costLE_bind (gcostGen f P mT mC rr scanOn) (h1.mono _ h2) hcert
  refine hbind.mono _ ?_
  unfold searchMax
  have : 4 * (P.κ * 2 ^ I * (Nat.sqrt r + 1)) + mC * (P.κ * 2 ^ I * (Nat.sqrt r + 1)) =
      (mC + 4) * (P.κ * 2 ^ I * (Nat.sqrt r + 1)) := by ring
  omega

theorem grover_cost_le (f : α → β) (P : Prm) (mT mC N : ℕ) (rr : ℕ → ℕ)
    (scanOn : Bool) (D : Finset α) (U : Finset β) (hDN : D.card ≤ N) :
    gcostGen f P mT mC rr scanOn (GQ.grover D U) ≤ groverMax P N := by
  show P.B * (∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) + Nat.sqrt D.card + 1) ≤
    P.B * (N * N + Nat.sqrt N + 1)
  refine Nat.mul_le_mul_left P.B ?_
  have hsqN : Nat.sqrt D.card ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hDN
  have hsum : ∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) ≤ N * N := by
    set U' := U.filter (fun u => u ∈ D.image f) with hU'
    have heq : ∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) =
        ∑ u ∈ U', Nat.sqrt (D.card * (cls D f u).card) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
      have hnot : u ∉ D.image f := by
        intro hmem
        exact hnu (Finset.mem_filter.2 ⟨hu, hmem⟩)
      have hemp : cls D f u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_cls] at hx
        exact hnot (Finset.mem_image.2 ⟨x, hx.1, hx.2⟩)
      simp [hemp]
    rw [heq]
    have hterm : ∀ u ∈ U', Nat.sqrt (D.card * (cls D f u).card) ≤ N := by
      intro u _
      have hc : (cls D f u).card ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hmul : D.card * (cls D f u).card ≤ N * N :=
        Nat.mul_le_mul hDN (hc.trans hDN)
      calc Nat.sqrt (D.card * (cls D f u).card) ≤ Nat.sqrt (N * N) := Nat.sqrt_le_sqrt hmul
        _ = N := Nat.sqrt_eq N
    have hcard : U'.card ≤ N := by
      have hsub : U' ⊆ D.image f := fun u hu => (Finset.mem_filter.1 hu).2
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hDN)
    calc ∑ u ∈ U', Nat.sqrt (D.card * (cls D f u).card)
        ≤ ∑ _u ∈ U', N := Finset.sum_le_sum hterm
      _ = U'.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right N hcard
  omega

theorem findLoop_costLE (f : α → β) (P : Prm) (mT mC N i r I : ℕ) (rr : ℕ → ℕ)
    (scanOn : Bool) :
    ∀ fuel (y : St α β) (s : ℕ), y.D.card ≤ N → s ≤ r →
      CostLE (gcostGen f P mT mC rr scanOn) (findLoop f N i r I fuel y s)
        (fuel * stepMaxGen P mC N r (rr i) I scanOn) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _
    exact CostLE.pure y _
  | succ fuel ih =>
    intro y s hDN hsr
    set M := stepMaxGen P mC N r (rr i) I scanOn with hM
    rw [findLoop]
    have hsp := searchP_costLE f P mT mC r rr scanOn y.D s I hsr
    refine (costLE_bind (gcostGen f P mT mC rr scanOn)
      (m := groverMax P N + max (if scanOn then N else 0) (P.C₁ * rr i) + fuel * M) hsp ?_).mono _ ?_
    · intro o
      cases o with
      | none => exact CostLE.pure _ _
      | some X =>
        have hgr := grover_cost_le f P mT mC N rr scanOn y.D (X.image f) hDN
        refine CostLE.query (GQ.grover y.D (X.image f)) _ _ (by omega) fun T => ?_
        have hD' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
          (Finset.card_le_card Finset.sdiff_subset).trans hDN
        set sc : ℕ := if scanOn then N else 0 with hsc_def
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
            refine (ih _ r hD' le_rfl).mono _ ?_
            have : P.C₁ * rr i ≤ max sc (P.C₁ * rr i) := le_max_right _ _
            omega
        · exact (ih _ (s - X.card) hD' (by omega)).mono _ (Nat.le_add_left _ _)
    · show searchMax P mC r I + (groverMax P N + max (if scanOn then N else 0) (P.C₁ * rr i) + fuel * M) ≤
        (fuel + 1) * M
      have : (fuel + 1) * M = M + fuel * M := by ring
      rw [this, hM, stepMaxGen]
      omega

theorem findLoop_support_sub (ans : (q : GQ α β) → PMF (GR α β q)) (f : α → β)
    (N i r I : ℕ) :
    ∀ fuel (y : St α β) (s : ℕ) (z : St α β),
      z ∈ (lawOut ans (findLoop f N i r I fuel y s)).support → z.D ⊆ y.D := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s z hz
    simp [findLoop, lawOut_pure, PMF.support_pure] at hz
    rw [hz]
  | succ fuel ih =>
    intro y s z hz
    rw [findLoop, lawOut_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨o, _, hz⟩ := hz
    cases o with
    | none =>
      simp [lawOut_pure, PMF.support_pure] at hz
      rw [hz]
    | some X =>
      rw [lawOut_query, PMF.mem_support_bind_iff] at hz
      obtain ⟨T, _, hz⟩ := hz
      have hsub : y.D \ T.biUnion Prod.snd ⊆ y.D := Finset.sdiff_subset
      split_ifs at hz with hA hB
      · rw [scanP, lawOut_query, PMF.mem_support_bind_iff] at hz
        obtain ⟨T', _, hz⟩ := hz
        simp [lawOut_pure, PMF.support_pure] at hz
        rw [hz]
        exact Finset.empty_subset _
      · rw [lawOut_query, PMF.mem_support_bind_iff] at hz
        obtain ⟨_, _, hz⟩ := hz
        exact (ih _ r z hz).trans hsub
      · exact (ih _ (s - X.card) z hz).trans hsub

end WorstCase

section PotentialArith

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem stepState_D_eq_restrictDom (f : α → β) (y : St α β) (X : Finset α) :
    (stepState f y X).D = restrictDom y.D f X := by
  ext x
  rw [mem_stepD]
  simp [restrictDom]

theorem stepState_classes {f : α → β} {y : St α β} {s : ℕ} {X : Finset α}
    (hX : Sound f y.D s X) :
    classes (stepState f y X).D f = classes y.D f \ X.image f := by
  rw [stepState_D_eq_restrictDom]
  exact (Targets.restrictDom_classes hX.2.1 hX.1).1

theorem stepState_classes_card_lt {f : α → β} {y : St α β} {s : ℕ} {X : Finset α}
    (hX : Sound f y.D s X) :
    (classes (stepState f y X).D f).card + 1 ≤ (classes y.D f).card := by
  rw [stepState_classes hX]
  have hsub : X.image f ⊆ classes y.D f := X_classes hX
  rw [Finset.card_sdiff_of_subset hsub]
  have hpos : 1 ≤ (X.image f).card := Finset.card_pos.2 (hX.2.1.1.image f)
  have hle : (X.image f).card ≤ (classes y.D f).card := Finset.card_le_card hsub
  omega

theorem stepState_cls_eq {f : α → β} {y : St α β} {X : Finset α} {u : β}
    (hu : u ∉ X.image f) :
    cls (stepState f y X).D f u = cls y.D f u := by
  rw [stepState_D_eq_restrictDom]
  exact Targets.cls_restrictDom_of_not_mem hu

omit [DecidableEq α] in
theorem groverPot_nonneg (f : α → β) (N : ℕ) (D : Finset α) : 0 ≤ groverPot f N D :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

omit [DecidableEq α] in
theorem remPot_nonneg (f : α → β) (P : Prm) (N : ℕ) (D : Finset α) : 0 ≤ remPot f P N D := by
  unfold remPot
  have := groverPot_nonneg f N D
  positivity

omit [DecidableEq α] in
theorem remPot_empty (f : α → β) (P : Prm) (N : ℕ) : remPot f P N ∅ = 0 := by
  simp [remPot, groverPot, classElems, classes]

omit [DecidableEq α] in
theorem remPot_eq_zero_of_classes_empty {f : α → β} {P : Prm} {N : ℕ} {D : Finset α}
    (h : (classes D f).card = 0) : remPot f P N D = 0 := by
  have he : classes D f = ∅ := Finset.card_eq_zero.1 h
  simp [remPot, groverPot, classElems, he]

theorem classes_subset_of_subset {f : α → β} {D₁ D₂ : Finset α} (h : D₁ ⊆ D₂) :
    classes D₁ f ⊆ classes D₂ f := by
  intro u hu
  rw [mem_classes_iff] at hu ⊢
  obtain ⟨⟨x, hx, rfl⟩, h2⟩ := hu
  exact ⟨⟨x, h hx, rfl⟩, h2.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

theorem groverPot_mono {f : α → β} {N : ℕ} {D₁ D₂ : Finset α} (h : D₁ ⊆ D₂) :
    groverPot f N D₁ ≤ groverPot f N D₂ := by
  unfold groverPot
  calc ∑ u ∈ classes D₁ f, Real.sqrt ((N : ℝ) * ((cls D₁ f u).card : ℝ))
      ≤ ∑ u ∈ classes D₁ f, Real.sqrt ((N : ℝ) * ((cls D₂ f u).card : ℝ)) := by
        refine Finset.sum_le_sum fun u _ => Real.sqrt_le_sqrt ?_
        have hc : (cls D₁ f u).card ≤ (cls D₂ f u).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ h)
        gcongr
    _ ≤ ∑ u ∈ classes D₂ f, Real.sqrt ((N : ℝ) * ((cls D₂ f u).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_of_subset h)
          fun _ _ _ => Real.sqrt_nonneg _

theorem classElems_mono {f : α → β} {D₁ D₂ : Finset α} (h : D₁ ⊆ D₂) :
    classElems D₁ f ≤ classElems D₂ f := by
  unfold classElems
  calc ∑ u ∈ classes D₁ f, (cls D₁ f u).card
      ≤ ∑ u ∈ classes D₁ f, (cls D₂ f u).card :=
        Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ h)
    _ ≤ ∑ u ∈ classes D₂ f, (cls D₂ f u).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_of_subset h) (fun _ _ _ => Nat.zero_le _)

theorem remPot_mono {f : α → β} {P : Prm} {N : ℕ} {D₁ D₂ : Finset α} (h : D₁ ⊆ D₂) :
    remPot f P N D₁ ≤ remPot f P N D₂ := by
  unfold remPot
  have h1 := groverPot_mono (f := f) (N := N) h
  have h2 : (classElems D₁ f : ℝ) ≤ (classElems D₂ f : ℝ) := by exact_mod_cast classElems_mono h
  gcongr

theorem groverPot_step {f : α → β} {N : ℕ} {y : St α β} {s : ℕ} {X : Finset α}
    (hX : Sound f y.D s X) :
    (∑ u ∈ X.image f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ))) +
      groverPot f N (stepState f y X).D = groverPot f N y.D := by
  unfold groverPot
  rw [stepState_classes hX]
  have hcong : ∑ u ∈ classes y.D f \ X.image f,
      Real.sqrt ((N : ℝ) * ((cls (stepState f y X).D f u).card : ℝ)) =
      ∑ u ∈ classes y.D f \ X.image f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [stepState_cls_eq (Finset.mem_sdiff.1 hu).2]
  rw [hcong, add_comm]
  exact Finset.sum_sdiff (X_classes hX)

theorem grover_step_le {f : α → β} {P : Prm} {mT mC N : ℕ} {rr : ℕ → ℕ} {scanOn : Bool}
    {y : St α β} {s : ℕ} {X : Finset α}
    (hN1 : 1 ≤ N) (hDN : y.D.card ≤ N) (hX : Sound f y.D s X) :
    (gcostGen f P mT mC rr scanOn (GQ.grover y.D (X.image f)) : ℝ) ≤
      3 * (P.B : ℝ) * ∑ u ∈ X.image f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) := by
  show ((P.B * (∑ u ∈ X.image f, Nat.sqrt (y.D.card * (cls y.D f u).card) +
      Nat.sqrt y.D.card + 1) : ℕ) : ℝ) ≤ _
  push_cast
  have hsum : ∑ u ∈ X.image f, ((Nat.sqrt (y.D.card * (cls y.D f u).card) : ℕ) : ℝ) ≤
      ∑ u ∈ X.image f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) := by
    refine Finset.sum_le_sum fun u _ => ?_
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    push_cast
    gcongr
  obtain ⟨u₀, hu₀⟩ := hX.2.1.1.image f
  have hc2 : 2 ≤ (cls y.D f u₀).card := (mem_classes_iff.1 (X_classes hX hu₀)).2
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1sq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hDsq : (Nat.sqrt y.D.card : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast hDN))
  have hNu : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * ((cls y.D f u₀).card : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hc1 : (1 : ℝ) ≤ (cls y.D f u₀).card := by exact_mod_cast (by omega : 1 ≤ (cls y.D f u₀).card)
    nlinarith
  have hsingle : Real.sqrt ((N : ℝ) * ((cls y.D f u₀).card : ℝ)) ≤
      ∑ u ∈ X.image f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) :=
    Finset.single_le_sum (f := fun u => Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)))
      (fun _ _ => Real.sqrt_nonneg _) hu₀
  have hB0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
  nlinarith

theorem classElems_step {f : α → β} {y : St α β} {s : ℕ} {X : Finset α}
    (hX : Sound f y.D s X) :
    X.card + classElems (stepState f y X).D f ≤ classElems y.D f := by
  have hXle : X.card ≤ ∑ u ∈ X.image f, (cls y.D f u).card := by
    have hsub : X ⊆ (X.image f).biUnion (cls y.D f) := fun x hx =>
      Finset.mem_biUnion.2 ⟨f x, Finset.mem_image_of_mem f hx, mem_cls.2 ⟨hX.1 hx, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have heq : (∑ u ∈ X.image f, (cls y.D f u).card) + classElems (stepState f y X).D f =
      classElems y.D f := by
    unfold classElems
    rw [stepState_classes hX]
    have hcong : ∑ u ∈ classes y.D f \ X.image f, (cls (stepState f y X).D f u).card =
        ∑ u ∈ classes y.D f \ X.image f, (cls y.D f u).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [stepState_cls_eq (Finset.mem_sdiff.1 hu).2]
    rw [hcong, add_comm]
    exact Finset.sum_sdiff (X_classes hX)
  omega

omit [DecidableEq β] in
theorem sound_card_ge_two {f : α → β} {D : Finset α} {s : ℕ} {X : Finset α}
    (hX : Sound f D s X) : 2 ≤ X.card := by
  obtain ⟨x, hx⟩ := hX.2.1.1
  obtain ⟨y', hy', hne, _⟩ := hX.2.1.2 x hx
  have h2 : ({x, y'} : Finset α) ⊆ X := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card h2
  rwa [Finset.card_pair hne.symm] at this

omit [DecidableEq β] in
/-- When the subset shrinks below `r / 2` (or below `2`), the total shrinkage `(r - s) + |X|`
is at least `r / 2`, so `restart_cost` bounds the rebuild charge `r` by `2 ((r - s) + |X|)`. -/
theorem setup_shrink_le {f : α → β} {y : St α β} {r s : ℕ} {X : Finset α}
    (hr2 : 2 ≤ r) (hX : Sound f y.D s X) (hsr : s ≤ r)
    (hB : s - X.card < 2 ∨ 2 * (s - X.card) < r) :
    (r : ℝ) ≤ 2 * (((r - s : ℕ) : ℝ) + (X.card : ℝ)) := by
  have hX2 : 2 ≤ X.card := sound_card_ge_two hX
  have hXs : X.card ≤ s := hX.2.2
  have hnat : r ≤ 2 * ((r - s) + X.card) := by omega
  have hhalf : (1 : ℝ) * ((r : ℝ) / 2) ≤ ((r - s : ℕ) : ℝ) + (X.card : ℝ) := by
    have : (r : ℝ) ≤ 2 * (((r - s : ℕ) : ℝ) + (X.card : ℝ)) := by exact_mod_cast hnat
    linarith
  simpa using restart_cost (r := (r : ℝ)) (removed := ((r - s : ℕ) : ℝ) + (X.card : ℝ))
    (resets := 1) hhalf

omit [DecidableEq α] in
theorem domClean_init (f : α → β) (D₀ : Finset α) : DomClean f D₀ (St.init D₀ : St α β) :=
  fun _ hx hnx => absurd hx hnx

theorem domClean_step {f : α → β} {D₀ : Finset α} {y : St α β} {s : ℕ} {X : Finset α}
    (hsat : SatInv f D₀ y) (hdom : DomClean f D₀ y) (hX : Sound f y.D s X) :
    DomClean f D₀ (stepState f y X) := by
  intro x hx hnx
  by_cases hxy : x ∈ y.D
  · have hfx : f x ∈ X.image f := by
      by_contra hnot
      exact hnx (mem_stepD.2 ⟨hxy, hnot⟩)
    exact (classes_sub hsat (X_classes hX hfx)).1
  · exact hdom x hx hxy

/-- When the remaining domain drops below `N / 2` under `DomClean`, the classical scan costs at
most `2 √N K^{3/4}` (via `domain_scan` and `classElems_le`). -/
theorem scan_step_le {f : α → β} {D₀ : Finset α} {N : ℕ} {y' : St α β}
    (hN4 : 4 ≤ N) (hNeq : D₀.card = N) (hsub : y'.D ⊆ D₀) (hdom : DomClean f D₀ y')
    (hA : 2 * y'.D.card < N) :
    (y'.D.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) := by
  have hrem_card : (D₀ \ y'.D).card = N - y'.D.card := by
    rw [Finset.card_sdiff_of_subset hsub, hNeq]
  have hrem_sub : D₀ \ y'.D ⊆ (classes D₀ f).biUnion (cls D₀ f) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_biUnion.2 ⟨f x, hdom x hx.1 hx.2, mem_cls.2 ⟨hx.1, rfl⟩⟩
  have hrem_le_2K : ((D₀ \ y'.D).card : ℝ) ≤ 2 * (Kc f D₀ : ℝ) := by
    have hnat : (D₀ \ y'.D).card ≤ 2 * Kc f D₀ :=
      (Finset.card_le_card hrem_sub).trans (Finset.card_biUnion_le.trans (classElems_le D₀ f))
    exact_mod_cast hnat
  have hhalf : (N : ℝ) / 2 < ((D₀ \ y'.D).card : ℝ) := by
    have : N < 2 * (D₀ \ y'.D).card := by omega
    have h' : (N : ℝ) < 2 * ((D₀ \ y'.D).card : ℝ) := by exact_mod_cast this
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK1 : (1 : ℝ) ≤ (Kc f D₀ : ℝ) := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    linarith
  have hdomScan := domain_scan hN0 hhalf hrem_le_2K
  have hsqrt_le : Real.sqrt (Kc f D₀ : ℝ) ≤ (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hyN : (y'.D.card : ℝ) ≤ (N : ℝ) := by
    have : y'.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hsub
    exact_mod_cast this
  calc (y'.D.card : ℝ) ≤ (N : ℝ) := hyN
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.sqrt (Kc f D₀ : ℝ) := hdomScan
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) := by gcongr

theorem Ist_pow_le {N r : ℕ} (hr : 0 < r) (hrN : r ≤ N) :
    (2 : ℝ) ^ (Ist N r) ≤ 68 * (N : ℝ) / (r : ℝ) := by
  set m : ℕ := 16 * N / r + 1 with hm
  have hdiv : 16 ≤ 16 * N / r := (Nat.le_div_iff_mul_le hr).2 (by omega)
  have hm1 : 1 < m := by omega
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm1
  have hpred : 2 ^ (Nat.clog 2 m).pred < m := Nat.pow_pred_clog_lt_self (by norm_num) hm1
  have hclog : 2 ^ Nat.clog 2 m < 2 * m := by
    have hsucc : Nat.clog 2 m = (Nat.clog 2 m).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
    rw [hsucc, pow_succ]
    omega
  have hIst_nat : 2 ^ Ist N r ≤ 4 * m := by
    unfold Ist
    rw [← hm, pow_succ]
    omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiv_r : ((16 * N / r : ℕ) : ℝ) ≤ 16 * (N : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos]
    have : (16 * N / r) * r ≤ 16 * N := Nat.div_mul_le_self (16 * N) r
    exact_mod_cast this
  have h1_le : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
    rw [one_le_div hrpos]
    exact_mod_cast hrN
  have hcast : (2 : ℝ) ^ Ist N r ≤ 4 * (((16 * N / r : ℕ) : ℝ) + 1) := by
    have : ((2 ^ Ist N r : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast hIst_nat
    simpa [hm] using this
  calc (2 : ℝ) ^ Ist N r ≤ 4 * (((16 * N / r : ℕ) : ℝ) + 1) := hcast
    _ ≤ 4 * (16 * (N : ℝ) / (r : ℝ) + (N : ℝ) / (r : ℝ)) := by linarith
    _ = 68 * (N : ℝ) / (r : ℝ) := by ring

theorem empty_search_cost_le (P : Prm) (mC N r : ℕ) (hr2 : 2 ≤ r) (hrN : r ≤ N) :
    ((searchMax P mC r (Ist N r) : ℕ) : ℝ) ≤ walkConst P mC * ((N : ℝ) / Real.sqrt (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsqpos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hpow := Ist_pow_le (by omega : 0 < r) hrN
  have hsq1 : (Nat.sqrt r : ℝ) + 1 ≤ 2 * Real.sqrt (r : ℝ) := by
    have h1 : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h2 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast (by omega : 1 ≤ r))
    linarith
  have hprod : (2 : ℝ) ^ Ist N r * ((Nat.sqrt r : ℝ) + 1) ≤ 136 * ((N : ℝ) / Real.sqrt (r : ℝ)) := by
    calc (2 : ℝ) ^ Ist N r * ((Nat.sqrt r : ℝ) + 1)
        ≤ (68 * (N : ℝ) / (r : ℝ)) * (2 * Real.sqrt (r : ℝ)) := by gcongr
      _ = 136 * ((N : ℝ) / Real.sqrt (r : ℝ)) := by
          rw [show (68 * (N : ℝ) / (r : ℝ)) * (2 * Real.sqrt (r : ℝ)) =
              136 * (N : ℝ) * Real.sqrt (r : ℝ) / (r : ℝ) by ring,
            show 136 * ((N : ℝ) / Real.sqrt (r : ℝ)) = 136 * (N : ℝ) / Real.sqrt (r : ℝ) by ring,
            div_eq_div_iff hrpos.ne' hsqpos.ne']
          calc 136 * (N : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)
              = 136 * (N : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by ring
            _ = 136 * (N : ℝ) * (r : ℝ) := by rw [Real.mul_self_sqrt hrpos.le]
  unfold searchMax walkConst
  push_cast
  have h1 : ((mC : ℝ) + 4) * ((P.κ : ℝ) * (2 : ℝ) ^ Ist N r * ((Nat.sqrt r : ℝ) + 1)) =
      ((mC : ℝ) + 4) * (P.κ : ℝ) * ((2 : ℝ) ^ Ist N r * ((Nat.sqrt r : ℝ) + 1)) := by ring
  rw [h1]
  calc ((mC : ℝ) + 4) * (P.κ : ℝ) * ((2 : ℝ) ^ Ist N r * ((Nat.sqrt r : ℝ) + 1))
      ≤ ((mC : ℝ) + 4) * (P.κ : ℝ) * (136 * ((N : ℝ) / Real.sqrt (r : ℝ))) := by gcongr
    _ = (544 + 136 * (mC : ℝ)) * (P.κ : ℝ) * ((N : ℝ) / Real.sqrt (r : ℝ)) := by ring
    _ ≤ (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ) * ((N : ℝ) / Real.sqrt (r : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith

/-- One search step under `I_Search`, bounded in terms of `findRate` via Lemma 2. -/
theorem searchP_findRate_le {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {rr : ℕ → ℕ} {mT mC N : ℕ} {scanOn : Bool}
    (hSearch : I_Search f aL aG P rr mT mC N)
    {D : Finset α} {s I r l : ℕ}
    (hcert : CertApp f N D s I) (hL : 1 ≤ (classes D f).card)
    (hr2 : 2 ≤ r) (hsr : s ≤ r) (hrs : r ≤ 2 * s)
    (hl1 : 1 ≤ l) (hlD : l ≤ (classes D f).card) :
    expCost (ansG f aL aG rr mT mC) (gcostGen f P mT mC rr scanOn) (searchP D s I) ≤
      ENNReal.ofReal (walkConst P mC * findRate (N : ℝ) (r : ℝ) (l : ℝ)) := by
  rw [searchP_expCost_gcostGen]
  refine (hSearch D s I hcert hL).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hs2, hsD, hDN, -, -⟩ := hcert
  have hDNr : (D.card : ℝ) ≤ N := by exact_mod_cast hDN
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hNpos : (0 : ℝ) < N := hDpos.trans_le hDNr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hlo : (r : ℝ) / 2 ≤ (s : ℝ) := by
    have : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hrs
    linarith
  have hhi : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  have hlDr : (l : ℝ) ≤ ((classes D f).card : ℝ) := by exact_mod_cast hlD
  have hq : (r : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2) ≤ pairProb D.card s := by
    calc (r : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2)
        = ((r : ℝ) / 2) ^ 2 / (2 * (N : ℝ) ^ 2) := by rw [div_pow, div_div]; congr 1; ring
      _ ≤ (s : ℝ) ^ 2 / (2 * (D.card : ℝ) ^ 2) := by gcongr
      _ ≤ pairProb D.card s := pairProb_ge hs2 hsD
  have hmark : min 1 ((l : ℝ) * ((r : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2))) / 2 ≤ markedFrac f D s := by
    refine le_trans ?_ (lemma2 (f := f) hs2 hsD hL)
    exact div_le_div_of_nonneg_right
      (min_le_min le_rfl (mul_le_mul hlDr hq (by positivity) (by positivity))) (by norm_num)
  obtain ⟨_, hrate⟩ := find_rate_bound hNpos hrpos hlpos hmark
  have hsqrt : (Nat.sqrt s : ℝ) ≤ Real.sqrt (r : ℝ) :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hhi)
  have hround : (Nat.sqrt s : ℝ) + 1 ≤ 2 * Real.sqrt (r : ℝ) := by
    linarith [Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ^ 2 ≤ r)]
  have hfr0 : 0 ≤ findRate (N : ℝ) (r : ℝ) (l : ℝ) := by unfold findRate; positivity
  unfold walkConst
  push_cast
  calc (136 + 4 * (mC : ℝ)) * ((P.κ : ℝ) * ((Nat.sqrt s : ℝ) + 1)) / Real.sqrt (markedFrac f D s)
      ≤ (136 + 4 * (mC : ℝ)) * ((P.κ : ℝ) * (2 * Real.sqrt (r : ℝ))) / Real.sqrt (markedFrac f D s) := by
        gcongr
    _ = ((272 + 8 * (mC : ℝ)) * (P.κ : ℝ)) * (Real.sqrt (r : ℝ) / Real.sqrt (markedFrac f D s)) := by
        ring
    _ ≤ ((272 + 8 * (mC : ℝ)) * (P.κ : ℝ)) * (4 * findRate (N : ℝ) (r : ℝ) (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = ((1088 + 32 * (mC : ℝ)) * (P.κ : ℝ)) * findRate (N : ℝ) (r : ℝ) (l : ℝ) := by ring
    _ ≤ (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ) * findRate (N : ℝ) (r : ℝ) (l : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hfr0
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hmC : (0 : ℝ) ≤ mC := Nat.cast_nonneg _
        linarith

theorem walkBudget_nonneg {N g : ℝ} (hN : 0 ≤ N) (_hr : 0 < rg N g) (k : ℕ) :
    0 ≤ walkBudget N g k := by
  unfold walkBudget findRate
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

theorem walkBudget_zero (N g : ℝ) : walkBudget N g 0 = N / Real.sqrt (rg N g) := by
  simp [walkBudget]

theorem walkBudget_succ (N g : ℝ) (k : ℕ) :
    walkBudget N g (k + 1) = walkBudget N g k + findRate N (rg N g) ((k : ℝ) + 1) := by
  unfold walkBudget
  rw [Finset.sum_range_succ, add_assoc]

theorem walkBudget_mono {N g : ℝ} {k₁ k₂ : ℕ} (hN : 0 ≤ N) (_hr : 0 < rg N g) (h : k₁ ≤ k₂) :
    walkBudget N g k₁ ≤ walkBudget N g k₂ := by
  unfold walkBudget
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) ?_)
  intro _ _ _
  unfold findRate
  positivity

theorem one_le_walkBudget {N g : ℝ} (hN : 4 ≤ N) (hr : 0 < rg N g) (hrN : rg N g ≤ N / 4) (k : ℕ) :
    1 ≤ walkBudget N g k := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, findRate N (rg N g) ((j : ℝ) + 1) :=
    Finset.sum_nonneg fun _ _ => by unfold findRate; positivity
  have hsq : Real.sqrt (rg N g) ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  have hdiv : 1 ≤ N / Real.sqrt (rg N g) := by
    rw [one_le_div (Real.sqrt_pos.2 hr)]
    exact hsq
  unfold walkBudget
  linarith

end PotentialArith

end U02C5
