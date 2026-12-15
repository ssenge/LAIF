import VCKernel.Match

/-!
# The half-integral kernel

`cn v ∈ {0, 1, 2}` is twice the LP value of `v`. `V1 cn` and `Vh cn` are the sets of value `1` and `1/2`.
-/

namespace VCKernel

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

/-- Nemhauser and Trotter, "Vertex packings: structural properties and algorithms", Math. Programming 8
(1975): for a loopless graph and an optimal half-integral solution of the vertex cover LP, given as twice
its value `cn v ∈ {0, 1, 2}`, some minimum vertex cover contains every vertex of value `1`. (The theorem also
says that the cover avoids the vertices of value `0`; that part is not used.) -/
def NemhauserTrotter (V : Type) [Fintype V] : Prop :=
  ∀ (adj : V → V → Prop), (∀ v w, adj v w → adj w v) → (∀ v, ¬ adj v v) → ∀ cn : V → ℕ,
    (∀ v, cn v ≤ 2) → (∀ v w, adj v w → 2 ≤ cn v + cn w) →
    (∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∀ v w, adj v w → 1 ≤ y v + y w) →
      (∑ v, (cn v : ℝ)) ≤ 2 * ∑ v, y v) →
    ∃ S : Finset V, Cov adj S ∧ (∀ S' : Finset V, Cov adj S' → S.card ≤ S'.card) ∧
      ∀ v, cn v = 2 → v ∈ S

/-- Vertices of LP value `1`. -/
noncomputable def V1 (cn : V → ℕ) : Finset V := Finset.univ.filter (fun v => cn v = 2)

/-- Vertices of LP value `1/2`. -/
noncomputable def Vh (cn : V → ℕ) : Finset V := Finset.univ.filter (fun v => cn v = 1)

theorem sum_cn (cn : V → ℕ) (hcn : ∀ v, cn v ≤ 2) :
    ∑ v, (cn v : ℝ) = 2 * (V1 cn).card + (Vh cn).card := by
  have : ∀ v, (cn v : ℝ) = 2 * (if cn v = 2 then 1 else 0) + (if cn v = 1 then 1 else 0) := by
    intro v
    have := hcn v
    interval_cases h : cn v <;> simp
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  simp [V1, Vh]

/-- Every cover of the edges inside the `1/2`-part has at least half as many vertices as that part, when
`cn` is optimal. -/
theorem half_le {adj : V → V → Prop} {cn : V → ℕ} (hcn : ∀ v, cn v ≤ 2)
    (hfeas : ∀ v w, adj v w → 2 ≤ cn v + cn w)
    (hopt : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∀ v w, adj v w → 1 ≤ y v + y w) →
      (∑ v, (cn v : ℝ)) ≤ 2 * ∑ v, y v)
    {T : Finset V} (hT : ∀ v w, adj v w → v ∈ Vh cn → w ∈ Vh cn → v ∈ T ∨ w ∈ T) :
    (Vh cn).card ≤ 2 * T.card := by
  have h := hopt (fun v => if (cn v = 2 ∨ v ∈ T) then 1 else 0) (fun v => by split_ifs <;> norm_num)
    (by
      intro v w hvw
      have hf := hfeas v w hvw
      have hv := hcn v
      have hw := hcn w
      by_cases a : cn v = 2
      · simp only [a, true_or, if_true]; split_ifs <;> norm_num
      by_cases b : cn w = 2
      · simp only [b, true_or, if_true]; split_ifs <;> norm_num
      have hv1 : v ∈ Vh cn := by simp [Vh]; omega
      have hw1 : w ∈ Vh cn := by simp [Vh]; omega
      rcases hT v w hvw hv1 hw1 with h | h
      · simp only [h, or_true, if_true]; split_ifs <;> norm_num
      · simp only [h, or_true, if_true]; split_ifs <;> norm_num)
  rw [sum_cn cn hcn, Finset.sum_boole] at h
  have hle : (Finset.univ.filter (fun v => cn v = 2 ∨ v ∈ T)).card ≤ (V1 cn).card + T.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro v hv
    rcases (Finset.mem_filter.1 hv).2 with h | h
    · exact Finset.mem_union_left _ (by simp [V1, h])
    · exact Finset.mem_union_right _ h
  have : ((Finset.univ.filter (fun v => cn v = 2 ∨ v ∈ T)).card : ℝ) ≤ (V1 cn).card + T.card := by
    exact_mod_cast hle
  have h2 : (Vh cn).card ≤ 2 * T.card := by
    have : (2 * (V1 cn).card + (Vh cn).card : ℝ) ≤ 2 * ((V1 cn).card + T.card) := by linarith
    have : ((Vh cn).card : ℝ) ≤ 2 * T.card := by linarith
    exact_mod_cast this
  exact h2

/-- If the graph has a vertex cover of size at most `k`, then, for an optimal half-integral `cn`,
`|V1| ≤ k` and the edges inside the `1/2`-part have a cover `T` inside that part with `|T| + |V1| ≤ k`. -/
theorem kernel_complete (hNT : NemhauserTrotter V) {adj : V → V → Prop}
    (hsymm : ∀ v w, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v) {cn : V → ℕ} (hcn : ∀ v, cn v ≤ 2)
    (hfeas : ∀ v w, adj v w → 2 ≤ cn v + cn w)
    (hopt : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∀ v w, adj v w → 1 ≤ y v + y w) →
      (∑ v, (cn v : ℝ)) ≤ 2 * ∑ v, y v)
    {k : ℕ} {S₀ : Finset V} (hS₀ : Cov adj S₀) (hk : S₀.card ≤ k) :
    (V1 cn).card ≤ k ∧ ∃ T : Finset V, T ⊆ Vh cn ∧
      (∀ v w, adj v w → v ∈ Vh cn → w ∈ Vh cn → v ∈ T ∨ w ∈ T) ∧ T.card + (V1 cn).card ≤ k := by
  obtain ⟨S, hc, hmin, hV1⟩ := hNT adj hsymm hirr cn hcn hfeas hopt
  have hSk : S.card ≤ k := (hmin S₀ hS₀).trans hk
  have hsub : V1 cn ⊆ S := fun v hv => hV1 v (by simpa [V1] using hv)
  have hdis : Disjoint (S ∩ Vh cn) (V1 cn) := by
    rw [Finset.disjoint_left]
    intro v hv hv1
    have := (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2
    have := (Finset.mem_filter.1 hv1).2
    omega
  refine ⟨(Finset.card_le_card hsub).trans hSk, S ∩ Vh cn, Finset.inter_subset_right, ?_, ?_⟩
  · intro v w hvw hv hw
    rcases hc v w hvw with h | h
    · exact Or.inl (Finset.mem_inter.2 ⟨h, hv⟩)
    · exact Or.inr (Finset.mem_inter.2 ⟨h, hw⟩)
  · rw [← Finset.card_union_of_disjoint hdis]
    refine (Finset.card_le_card ?_).trans hSk
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_inter.1 h).1
    · exact hsub h

/-- The cover `C` of the double cover gives a feasible half-integral solution, which is optimal because
`|C|` equals the size of a matching. -/
theorem cz_opt {adj : V → V → Prop} (hsymm : ∀ v w, adj v w → adj w v) {M : Finset (V × V)}
    (hM : IsMatch adj M) {Z : Finset V} (hZ : Z ⊆ rm M)
    (hC : ∀ v w, adj v w → lpred M Z v ∨ rpred Z w) :
    (∀ v, cz M Z v ≤ 2) ∧ (∀ v w, adj v w → 2 ≤ cz M Z v + cz M Z w) ∧
    (∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∀ v w, adj v w → 1 ≤ y v + y w) →
      (∑ v, (cz M Z v : ℝ)) ≤ 2 * ∑ v, y v) := by
  refine ⟨fun v => cnt_le_two _ _ v, fun v w h => cnt_feasible adj hsymm _ _ hC h, ?_⟩
  intro y hy0 hy
  have h1 : ((∑ v, cz M Z v : ℕ) : ℝ) = M.card := by rw [sum_cz hM hZ]
  push_cast at h1
  rw [h1]
  exact card_le_lp hM y hy0 hy

/-- The output step: if `T` covers the edges inside the `1/2`-part, then `V1 ∪ T` is a vertex cover. -/
theorem cover_out {adj : V → V → Prop} (hsymm : ∀ v w, adj v w → adj w v) {M : Finset (V × V)}
    {Z : Finset V} (hC : ∀ v w, adj v w → lpred M Z v ∨ rpred Z w) {T : Finset V}
    (hT : ∀ v w, adj v w → v ∈ Vh (cz M Z) → w ∈ Vh (cz M Z) → v ∈ T ∨ w ∈ T) :
    Cov adj (V1 (cz M Z) ∪ T) := by
  intro v w h
  have := cover_of_kernel adj hsymm (lpred M Z) (rpred Z) hC (fun v => v ∈ T)
    (fun v w h hv hw => hT v w h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)) h
  rcases this with (a | a) | (a | a)
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩))
  · exact Or.inl (Finset.mem_union_right _ a)
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩))
  · exact Or.inr (Finset.mem_union_right _ a)

end VCKernel
