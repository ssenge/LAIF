import U11N10_Iface
/-!
# Theorem 5(a) and Corollary 6 in the iteration world

* `rw_monoRed`    the reduction predicate `RedRW Good` is monotone in the factor.
* `rw_thm5a_abs`  Theorem 5(a) for an abstract reduction predicate with `I_Prop22Fl`.
* `rw_thm5a`      Theorem 5(a) for `RedRW Good`.
* `rw_cor6`       Corollary 6 from the rescaling hypothesis.
-/
open Real MlweC MlweE MlweH

namespace U11N10

variable {ι : ℕ → Par → Type}

/-- `RedRW Good` is monotone in the factor. -/
theorem rw_monoRed (Good : ∀ c P, ι c P → ℝ → Prop) : MonoRed (RedRW Good) := by
  intro c P F F' hF h hc i
  obtain ⟨r, hr, hrF, hG⟩ := h hc i
  exact ⟨r, hr, hrF.trans hF, hG⟩

/-- Theorem 5(a) for an abstract monotone reduction predicate satisfying `I_Prop22Fl`. -/
theorem rw_thm5a_abs {Red : ℕ → Par → ℝ → Prop} {Good : ∀ c P, ι c P → ℝ → Prop} {C1 Ce : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (hm : MonoRed Red) (I : I_Prop22Fl Red Good C1 Ce) :
    Thm5aStmt Red :=
  thm5a_of_core hm hC1 hCe
    (U11M4.iterCore_pointwise hC1 hCe I.1 I.2.1 I.2.2.1 I.2.2.2)

/-- A positive radius stays positive after one round. -/
lemma inv_sw_pos {C1 Ce : ℝ} {c : ℕ} {P : Par} (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : Cond c P)
    {r : ℝ} (hr : 0 < r) : 0 < 1 / sw C1 (kappa Ce P) P (r / P.q) := by
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hκ : 0 < kappa Ce P := kappa_pos hb hCe
  rw [MlweG.inv_sw_eq_contr hα hq2]
  unfold MlweB.contr
  have : (0 : ℝ) < P.n := by linarith
  positivity

/-- Theorem 5(a) for the world predicate `RedRW Good`: only the three clauses of the round
statement are needed. -/
theorem rw_thm5a {Good : ∀ c P, ι c P → ℝ → Prop} {C1 Ce : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (I : I_Step Good C1 Ce) : Thm5aStmt (RedRW Good) := by
  obtain ⟨h1, h2, h3⟩ := I
  refine thm5a_of_core (rw_monoRed Good) hC1 hCe
    (U11M4.iterCore_pointwise (Good := fun c P i r => 0 < r ∧ Good c P i r) hC1 hCe
      ?_ ?_ ?_ ?_)
  · intro c P i r r' hc hr hrr h
    exact ⟨hr.trans_le hrr, h1 c P i r r' hc hr hrr h.2⟩
  · intro c P i hc
    obtain ⟨r0, hr0, h⟩ := h2 c P i hc
    exact ⟨r0, hr0, hr0, h⟩
  · intro c P i r hc hqr hle h
    exact ⟨inv_sw_pos hC1 hCe hc h.1, h3 c P i r hc hqr hle h.2⟩
  · intro c P F hc h _ i
    exact ⟨F, (h i).1, le_rfl, (h i).2⟩

/-- Corollary 6 for the world predicates `RedRW Good` and `RedS` under the rescaling hypothesis. -/
theorem rw_cor6 {Good : ∀ c P, ι c P → ℝ → Prop} {C1 Ce : ℝ} {RedS : ℕ → Par → ℝ → Prop}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (I : I_Step Good C1 Ce)
    (hS : SphereRescale (RedRW Good) RedS) : Cor6Stmt RedS :=
  cor6_of_core (rw_monoRed Good) (rw_thm5a hC1 hCe I) hS

/-- Corollary 6 for an abstract monotone reduction predicate satisfying `I_Prop22Fl`. -/
theorem rw_cor6_abs {Red RedS : ℕ → Par → ℝ → Prop} {Good : ∀ c P, ι c P → ℝ → Prop}
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hm : MonoRed Red)
    (I : I_Prop22Fl Red Good C1 Ce) (hS : SphereRescale Red RedS) : Cor6Stmt RedS :=
  cor6_of_core hm (rw_thm5a_abs hC1 hCe hm I) hS

end U11N10
