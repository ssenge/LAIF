import U12Q3_Core
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
/-! (iii) Gram-Schmidt norms along the sequence `b_1, T b_1, ..., T^{c-1} b_1, b_2, ...`. -/

namespace U12Q3

variable {n : ℕ} (T : E n →ₗᵢ[ℝ] E n) {c : ℕ} (hc : 0 < c) (hTc : ∀ x, T^[c] x = x)

lemma norm_vec {r : ℕ} (b : Fin r → E n) (p : Fin r × Fin c) : ‖vec T c b p‖ = ‖b p.1‖ :=
  norm_iter T _ _

omit hc hTc in
lemma gsB_le_norm {r : ℕ} (b : Fin r → E n) (i : Fin r) : gsB b i ≤ ‖b i‖ := by
  have := Metric.infDist_le_dist_of_mem (x := b i)
    (Submodule.zero_mem (Submodule.span ℝ {w | ∃ i' : Fin r, i' < i ∧ w = b i'}))
  simpa [gsB, dist_zero_right] using this

omit hc hTc in
lemma gsSeq_le_norm {r : ℕ} (b : Fin r → E n) (p : Fin r × Fin c) :
    gsSeq T c b p ≤ ‖b p.1‖ := by
  have := Metric.infDist_le_dist_of_mem (x := vec T c b p) (Submodule.zero_mem (predSpan T c b p))
  rw [← norm_vec T b p]
  simpa [gsSeq, dist_zero_right] using this

omit hc hTc in
/-- (iii) the Gram-Schmidt norm of `T^j b_i` in the sequence is at most `‖b~_i‖`. -/
theorem gsSeq_le_gsB {r : ℕ} (b : Fin r → E n) (p : Fin r × Fin c) :
    gsSeq T c b p ≤ gsB b p.1 := by
  obtain ⟨i, j⟩ := p
  have hsub : Submodule.span ℝ {w | ∃ i' : Fin r, i' < i ∧ w = b i'} ≤
      (predSpan T c b (i, j)).comap (T.toLinearMap ^ j.val) := by
    rw [Submodule.span_le]
    rintro _ ⟨i', hi, rfl⟩
    show (T.toLinearMap ^ j.val) (b i') ∈ predSpan T c b (i, j)
    rw [Module.End.pow_apply]
    refine Submodule.subset_span ⟨(i', j), ?_, rfl⟩
    exact Prod.Lex.lt_iff.2 (Or.inl hi)
  unfold gsB gsSeq
  rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
  intro w hw
  have h1 : (T.toLinearMap ^ j.val) w ∈ predSpan T c b (i, j) := hsub hw
  have h2 := Metric.infDist_le_dist_of_mem (x := vec T c b (i, j)) h1
  refine h2.trans (le_of_eq ?_)
  rw [dist_eq_norm, dist_eq_norm, Module.End.pow_apply, vec, ← norm_iter T j.val (b i - w)]
  congr 1
  have : (T.toLinearMap ^ j.val) (b i - w) = (T.toLinearMap ^ j.val) (b i) - (T.toLinearMap ^ j.val) w :=
    map_sub _ _ _
  rw [Module.End.pow_apply] at this
  simp [Module.End.pow_apply]

omit hc hTc in
/-- The vectors of the sequence that are not in the span of their predecessors span `S`. -/
theorem kept_span {r : ℕ} (b : Fin r → E n) :
    Submodule.span ℝ (vec T c b '' kept T c b) = S T c b := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, _, rfl⟩
    exact Submodule.subset_span ⟨p, rfl⟩
  · rw [S, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have key : ∀ q : Lex (Fin r × Fin c), vec T c b (ofLex q) ∈
        Submodule.span ℝ (vec T c b '' kept T c b) := by
      intro q
      induction q using WellFoundedLT.induction with
      | _ q ih =>
        by_cases h : ofLex q ∈ kept T c b
        · exact Submodule.subset_span ⟨_, h, rfl⟩
        · have h' : vec T c b (ofLex q) ∈ predSpan T c b (ofLex q) := not_not.1 h
          refine (Submodule.span_le.2 ?_) h'
          rintro _ ⟨q', hq', rfl⟩
          exact ih (toLex q') (by simpa using hq')
    exact key (toLex p)

end U12Q3
