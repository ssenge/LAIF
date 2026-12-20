import U08Q_Hyp

/-!
# Time, queries and classical space of Theorem 2 without the qubit premises

`WithinT` keeps the first four clauses of `U08CM.Within`. The theorem `theorem2_time`
needs only the decoder time clause `U08Q.DecoderTime` and the cost hypotheses of the
price tables, with no workspace bound and no quantum space bound.
-/

namespace U08M3

open U08CM

noncomputable section

/-- Queries, gates, elapsed time and classical bits are each at most
`2 ^ (E sqrt (log_2 p))`. -/
def WithinT (p E : ℕ) (o : ℕ → ℕ) (r : Resources) : Prop :=
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.queries ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.gates ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E (r.time (o (Nat.clog 2 p))) ∧
  ExpBound (Real.sqrt (Real.logb 2 p)) E r.bits

/-- The qubit clause of `U08CM.Within`. -/
def QubitClause (p K : ℕ) (r : Resources) : Prop :=
  (r.qubits : ℝ) ≤ (4 * (K : ℝ) + 503) * Real.logb 2 p

/-- The split of `U08CM.Within` into `WithinT` and the qubit clause is exact. -/
theorem theorem2_split_exact (p E K : ℕ) (o : ℕ → ℕ) (r : Resources) :
    Within p E K o r ↔ WithinT p E o r ∧ QubitClause p K r :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩, fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- Queries, gates and classical bits of `reconstruction` at `p` do not depend on the
workspace function and on the quantum space of the decoder. -/
theorem reconstruction_time_indep_scratch (p : ℕ) [Fact p.Prime] (c : U08T1.Costs)
    (w s₁ s₂ : ℕ → ℕ) (D₁ D₂ : ℕ → DecoderCounters)
    (h1 : (D₁ p).draws = (D₂ p).draws) (h2 : (D₁ p).gates = (D₂ p).gates)
    (h3 : (D₁ p).bits = (D₂ p).bits) :
    (reconstruction p c w s₁ D₁).queries = (reconstruction p c w s₂ D₂).queries ∧
    (reconstruction p c w s₁ D₁).gates = (reconstruction p c w s₂ D₂).gates ∧
    (reconstruction p c w s₁ D₁).bits = (reconstruction p c w s₂ D₂).bits := by
  by_cases h : 17 ≤ p
  · simp [reconstruction, h, sieve, h1, h2, h3]
  · simp [reconstruction, h]

theorem withinT_congr {p E : ℕ} {o : ℕ → ℕ} {r r' : Resources}
    (hq : r.queries = r'.queries) (hg : r.gates = r'.gates) (hb : r.bits = r'.bits)
    (h : WithinT p E o r') : WithinT p E o r := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [WithinT, Resources.time, hq, hg, hb]
  exact ⟨a, b, c, d⟩

/-- Theorem 2, time, queries and classical bits, with no workspace bound and no
quantum space bound. -/
theorem theorem2_time (c : U08T1.Costs) (w o scratch : ℕ → ℕ) (D : ℕ → DecoderCounters)
    {A k K : ℕ}
    (hR : U08T1.RootFindingCost c) (hF : U08T1.FourierCost c) (hP : U08T1.PhaseCost c)
    (hw : FieldCost w A k) (ho : OracleCost o A k) (hdt : U08Q.DecoderTime D K) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      WithinT p E o (reconstruction p c w scratch D) := by
  let D₀ : ℕ → DecoderCounters := fun p => { D p with qubits := 0 }
  have hd0 : DecoderCost D₀ K :=
    (U08Q.decoderCost_iff D₀ K).2 ⟨hdt, fun p _ _ => Nat.zero_le _⟩
  obtain ⟨E, hE⟩ := theorem2 c w o (fun _ => 0) D₀ hR hF hP hw ho (fun L => Nat.zero_le _) hd0
  refine ⟨E, fun p inst hp => ?_⟩
  obtain ⟨hq, hg, hb⟩ := reconstruction_time_indep_scratch p c w scratch (fun _ => 0) D D₀
    rfl rfl rfl
  obtain ⟨a, b, c', d, -⟩ := hE p hp
  exact withinT_congr hq hg hb ⟨a, b, c', d⟩

/-- The qubit clause of Theorem 2 under the workspace and decoder space premises. -/
theorem qubit_clause (c : U08T1.Costs) (w o scratch : ℕ → ℕ) (D : ℕ → DecoderCounters)
    {A k K : ℕ}
    (hR : U08T1.RootFindingCost c) (hF : U08T1.FourierCost c) (hP : U08T1.PhaseCost c)
    (hw : FieldCost w A k) (ho : OracleCost o A k)
    (hs : WorkspaceCost scratch K) (hd : DecoderCost D K)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    QubitClause p K (reconstruction p c w scratch D) := by
  obtain ⟨B, j, hc⟩ := U08T1.totalCost_poly c hR hF hP
  unfold reconstruction
  split
  · exact (sieve_bound p (by assumption) c w o scratch D hw ho hs hd hc).2.2.2.2
  · exact (exhaustive_bound p (Fact.out : p.Prime).two_le (by omega) w o hw ho K B j).2.2.2.2

/-- `U08CM.theorem2` as a corollary of `theorem2_time` and the qubit clause. -/
theorem theorem2_of_time (c : U08T1.Costs) (w o scratch : ℕ → ℕ) (D : ℕ → DecoderCounters)
    {A k K : ℕ}
    (hR : U08T1.RootFindingCost c) (hF : U08T1.FourierCost c) (hP : U08T1.PhaseCost c)
    (hw : FieldCost w A k) (ho : OracleCost o A k)
    (hs : WorkspaceCost scratch K) (hd : DecoderCost D K) :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Within p E K o (reconstruction p c w scratch D) := by
  obtain ⟨E, hE⟩ := theorem2_time c w o scratch D hR hF hP hw ho
    ((U08Q.decoderCost_iff D K).1 hd).1
  exact ⟨E, fun p inst hp =>
    (theorem2_split_exact p E K o _).2 ⟨hE p hp, qubit_clause c w o scratch D hR hF hP hw ho hs hd p hp⟩⟩

/-! ### Non-vacuity -/

/-- A workspace of `10^9` bits at every size violates `WorkspaceCost` for every `K`. -/
theorem bigScratch_not_workspace (K : ℕ) : ¬ WorkspaceCost (fun _ => 10 ^ 9) K := by
  intro h
  have := h 0
  simp at this

/-- `sampleDecoder` with a workspace violating `WorkspaceCost` satisfies `theorem2_time`
at `p = 17`; `badSpace` satisfies `DecoderTime` and the conclusion of `theorem2_time`
for all primes while failing `DecoderSpace` for every `K`. -/
theorem theorem2_time_content :
    (∀ K : ℕ, ¬ WorkspaceCost (fun _ => 10 ^ 9) K) ∧
    (∃ E, WithinT 17 E unitPrice
      (reconstruction 17 U08T1.polyCosts unitPrice (fun _ => 10 ^ 9) sampleDecoder)) ∧
    (∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      WithinT p E unitPrice (reconstruction p U08T1.polyCosts unitPrice id U08Q.badSpace)) ∧
    (∀ K : ℕ, U08Q.DecoderTime U08Q.badSpace K ∧ ¬ U08Q.DecoderSpace U08Q.badSpace K) := by
  obtain ⟨hr, hf, hp⟩ := U08T1.polyCosts_hyps
  have hw : FieldCost unitPrice 1 0 := by intro L; simp [unitPrice]
  have ho : OracleCost unitPrice 1 0 := by intro L; simp [unitPrice]
  obtain ⟨E, hE⟩ := theorem2_time _ _ _ (fun _ => 10 ^ 9) _ hr hf hp hw ho
    U08Q.sampleDecoder_time
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact ⟨bigScratch_not_workspace, ⟨E, hE 17 (by norm_num)⟩,
    theorem2_time _ _ _ _ _ hr hf hp hw ho (U08Q.badSpace_time 1),
    fun K => ⟨U08Q.badSpace_time K, U08Q.badSpace_not_space K⟩⟩

/-! ### Failing case: exponentially many draws -/

/-- A decoder drawing `2 ^ p` samples. -/
def expDraws (p : ℕ) : DecoderCounters := ⟨2 ^ p, 1, 1, 0⟩

theorem not_expBound_two_pow (K : ℕ) {p : ℕ} (hp : K ^ 2 < p) (hp2 : 2 ≤ p) :
    ¬ ExpBound (Real.sqrt (Real.logb 2 p)) K (2 ^ p) := by
  intro h
  unfold ExpBound at h
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlt : Real.logb 2 (p : ℝ) < p := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpR, Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  have hl0 : 0 ≤ Real.logb 2 (p : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ p))
  set x := Real.sqrt (Real.logb 2 (p : ℝ)) with hx
  have hx2 : x ^ 2 = Real.logb 2 p := Real.sq_sqrt hl0
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hK : (K : ℝ) ^ 2 < p := by exact_mod_cast hp
  have hsq : ((K : ℝ) * x) ^ 2 < (p : ℝ) ^ 2 := by
    rw [mul_pow, hx2]
    have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
    nlinarith
  have hKx : (K : ℝ) * x < p := lt_of_pow_lt_pow_left₀ 2 hpR.le hsq
  have h2 : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ (p : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [h2] at h
  have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  linarith

/-- The decoder with `2 ^ p` draws violates `DecoderTime` for every `K`. -/
theorem expDraws_not_time (K : ℕ) : ¬ U08Q.DecoderTime expDraws K := by
  intro h
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max 17 (K ^ 2 + 1))
  have := (h p hp ((le_max_left _ _).trans hge)).1
  exact not_expBound_two_pow K (by have := (le_max_right _ _).trans hge; omega)
    hp.two_le this

theorem expDraws_queries_ge (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) :
    2 ^ p ≤ (reconstruction p U08T1.polyCosts unitPrice id expDraws).queries := by
  rw [reconstruction, if_pos hp]
  simp only [sieve, expDraws]
  have hm : 1 ≤ offsets p := by
    have h := (offset_bounds p).1
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have : (0 : ℝ) < offsets p := by linarith
    exact_mod_cast this
  have hr : 1 ≤ rounds p := by
    unfold rounds
    have : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
    omega
  calc 2 ^ p = 1 * (1 * 2 ^ p) := by ring
    _ ≤ rounds p * (offsets p * 2 ^ p) := Nat.mul_le_mul hr (Nat.mul_le_mul hm le_rfl)
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      refine le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- For every `E` the time clause of `WithinT` fails at some prime for the decoder with
`2 ^ p` draws. -/
theorem expDraws_not_withinT (E : ℕ) :
    ¬ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      WithinT p E unitPrice (reconstruction p U08T1.polyCosts unitPrice id expDraws) := by
  intro h
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max 17 (E ^ 2 + 1))
  haveI : Fact p.Prime := ⟨hp⟩
  have h17 : 17 ≤ p := (le_max_left _ _).trans hge
  have hE : E ^ 2 < p := by have := (le_max_right _ _).trans hge; omega
  obtain ⟨-, -, ht, -⟩ := h p (by omega)
  have hq := expDraws_queries_ge p h17
  have hle : (reconstruction p U08T1.polyCosts unitPrice id expDraws).queries ≤
      (reconstruction p U08T1.polyCosts unitPrice id expDraws).time
        (unitPrice (Nat.clog 2 p)) := by
    simp [Resources.time, unitPrice]
  exact not_expBound_two_pow E hE hp.two_le (ht.smaller (hq.trans hle))

end
end U08M3
