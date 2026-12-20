import U11N39_Main
import U11N10_Main

/-!
# Theorem 1 for conductors `c = 2^j`

`Thm1Stmt Red`: there is an absolute constant `C > 0` such that for every `j ≥ 2` and every
parameter set over the conductor `2^j` with `C n^{1/2} κ ≤ α q`, the reduction `Red` holds within
the factor `C n κ / α`. It is the restriction of Theorem 5(a) to powers of two, and it does not use
the one-round premise.
-/

noncomputable section

namespace U11M1

/-- Theorem 1 (conductor `c = 2N`, `N = 2^{j-1}` a power of two, `j ≥ 2`). -/
def Thm1Stmt (Red : ℕ → MlweC.Par → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (P : MlweC.Par), 2 ≤ j → MlweC.Cond (2 ^ j) P →
    C * Real.sqrt P.n * MlweC.kappa C P ≤ P.α * P.q →
      Red (2 ^ j) P (C * P.n * MlweC.kappa C P / P.α)

/-- Theorem 1 follows from Theorem 5(a) by restriction to the conductors `2^j`. -/
theorem thm1_of_thm5a {Red : ℕ → MlweC.Par → ℝ → Prop} (h : MlweC.Thm5aStmt Red) :
    Thm1Stmt Red := by
  obtain ⟨C, hC, H⟩ := h
  exact ⟨C, hC, fun j P _ hc hb => H _ P hc hb⟩

/-- Theorem 1 for the world predicate `RedRW Good`. -/
theorem thm1_RW {ι : ℕ → MlweC.Par → Type} {Good : ∀ c P, ι c P → ℝ → Prop} {C1 Ce : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (I : U11N10.I_Step Good C1 Ce) :
    Thm1Stmt (U11N10.RedRW Good) :=
  thm1_of_thm5a (U11N10.rw_thm5a hC1 hCe I)

/-- Theorem 1 for the reduction predicate `RedFinal C1 Ce`. -/
theorem thm1_final
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    Thm1Stmt (U11N25.RedFinal C1 Ce) :=
  thm1_of_thm5a (U11N25.thm5a_final h53 hBtail hF23c hLI hC hL h32c hFa hLI3 hC1 hCe)

/-- Failing case: the empty reduction does not satisfy Theorem 1. -/
lemma thm1_not_trivial : ¬ Thm1Stmt (fun _ _ _ => False) := by
  rintro ⟨C, hC, H⟩
  obtain ⟨q, hc, hq⟩ := MlweC.hyps_satisfiable C 1
  rw [mul_one] at hq
  exact H 2 _ le_rfl (by simpa using hc) hq

/-- Non-vacuity: the full reduction satisfies Theorem 1. -/
lemma thm1_nonvac : Thm1Stmt (fun _ _ _ => True) := ⟨1, one_pos, fun _ _ _ _ _ => trivial⟩

/-- The reduction `RedFinal` is vacuous at the conductors `2^j` with `j < 5`. -/
lemma redFinal_vacuous (C1 Ce : ℝ) {j : ℕ} (hj : j < 5) (P : MlweC.Par) (F : ℝ) :
    U11N25.RedFinal C1 Ce (2 ^ j) P F := by
  intro ⟨k, hk, hkj⟩
  have : j = k := Nat.pow_right_injective (le_refl 2) hkj
  omega

/-- Content: at the conductor `32` the class of instances is non-empty and some instance has
success probability at least `1/2`. -/
theorem redFinal_nonempty_c32 {Q : U11M7.QInterface U11NV.lat16 U11NV.R_val}
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    (hAll : U11N29.Lemma194All Q) :
    ∃ i : U11N25.ClosedSolverInst2 1 1 32 U11NV.par16, 1 / 2 ≤ U11N26.succProb i := by
  obtain ⟨i, _, h, _⟩ := U11N39.thm5a_c32_explicit h53 hBtail hF23c hLI hC hL h32c hFa hLI3 hAll
  exact ⟨i, h⟩

end U11M1
