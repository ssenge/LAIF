import Mathlib
import U12A1_Defs
import CycG
import U12Y5_Inst
import U12Y5_Oracle

/-!
# Runs of oracle programs against a filtration oracle

The cost of a run is its own steps plus the steps charged by the answers, which is at most the
number of queries times the step bound of the specification. The outcome of a run depends on the
oracle only through its answers on the queried points.
-/

open CycA U12A1 CycG

namespace U12Y5

/-- Answers of the filtration oracle in a uniform type: the rank and the chain `(s, X)`. -/
def FiltAns : Type := Σ r : ℕ, ℕ × (ℕ → Submodule ℤ (Fin r → ℤ))

variable {c : ℕ}

/-- The oracle read as a function into `FiltAns × ℕ` for the oracle programs. -/
def oracleOf (O : FiltOracle c) : FiltInst c → FiltAns × ℕ :=
  fun x => (⟨x.r, (O x).1.s, (O x).1.X⟩, (O x).2)

/-- The cost bound of a run: own steps plus oracle steps are at most own steps plus
`q0 * T r0 β` when there are at most `q0` queries, each on an instance of bit length at most `β`
and rank at most `r0`, and `T` is monotone in the rank. -/
theorem run_cost {α : Type} (p : Prog (FiltInst c) FiltAns α) {O : FiltOracle c} {T : ℕ → ℕ → ℕ}
    (hO : O.Spec T) (hT : ∀ β r r', r ≤ r' → T r β ≤ T r' β) (q0 β r0 : ℕ)
    (hq : (p.trace (oracleOf O)).qs.length ≤ q0)
    (hb : ∀ x ∈ (p.trace (oracleOf O)).qs, x.bits ≤ β ∧ x.r ≤ r0) :
    (p.trace (oracleOf O)).own + (p.trace (oracleOf O)).osteps ≤
      (p.trace (oracleOf O)).own + q0 * T r0 β := by
  have h := Prog.osteps_le (oracleOf O) p (T r0 β) (by
    intro y hy
    obtain ⟨h1, h2⟩ := hb y hy
    exact ((hO y β h1).2).trans (hT β _ _ h2))
  have : (p.trace (oracleOf O)).osteps ≤ q0 * T r0 β :=
    h.trans (Nat.mul_le_mul_right _ hq)
  omega

/-- The outcome depends on the oracle only through its answers on the queried points. -/
theorem trace_congr {α : Type} (p : Prog (FiltInst c) FiltAns α)
    (o o' : FiltInst c → FiltAns × ℕ)
    (h : ∀ x ∈ (p.trace o).qs, o x = o' x) : p.trace o = p.trace o' := by
  induction p with
  | ret a => rfl
  | tick k p ih =>
    have := ih (by simpa [Prog.trace] using h)
    simp only [Prog.trace, this]
  | query i f ih =>
    have hi : o i = o' i := h i (by simp [Prog.trace])
    have := ih (o i).1 (by
      intro x hx
      exact h x (by simp [Prog.trace, hx]))
    simp only [Prog.trace, ← hi, this]

/-- The one-query decoder shape: charge `a`, ask the oracle about `x`, charge `b`, return `f` of
the answer. -/
def oneQuery {α : Type} (x : FiltInst c) (a b : ℕ) (f : FiltAns → α) : Prog (FiltInst c) FiltAns α :=
  .tick a (.query x fun ans => .tick b (.ret (f ans)))

/-- Cost of a one-query program: own steps plus `T r0 β`, for an instance of bit length at most
`β` and rank at most `r0`. -/
theorem theorem18_cost {α : Type} {O : FiltOracle c} {T : ℕ → ℕ → ℕ} (hO : O.Spec T)
    (hT : ∀ β r r', r ≤ r' → T r β ≤ T r' β) (x : FiltInst c) (a b : ℕ) (f : FiltAns → α)
    (β r0 : ℕ) (hx : x.bits ≤ β) (hr : x.r ≤ r0) :
    ((oneQuery x a b f).trace (oracleOf O)).own + ((oneQuery x a b f).trace (oracleOf O)).osteps ≤
      (a + b) + T r0 β := by
  have h := run_cost (oneQuery x a b f) hO hT 1 β r0
    (by simp [oneQuery, Prog.trace]) (by
      intro y hy
      simp [oneQuery, Prog.trace] at hy
      subst hy; exact ⟨hx, hr⟩)
  have e : ((oneQuery x a b f).trace (oracleOf O)).own = a + b := by
    simp [oneQuery, Prog.trace]; ring
  rw [e] at h ⊢
  simpa using h

end U12Y5
