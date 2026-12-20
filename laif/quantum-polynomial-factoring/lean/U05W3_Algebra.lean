import U05W3_Prog

namespace U05W3
open scoped ENNReal

/-- Apply a function to every charge of a program. -/
def Prog.map (f : ℝ≥0∞ → ℝ≥0∞) : Prog → Prog
  | .skip => .skip
  | .charge c => .charge (f c)
  | .seq a b => .seq (a.map f) (b.map f)
  | .flip p hp a b => .flip p hp (a.map f) (b.map f)
  | .until p hp b => .until p hp (b.map f)

/-- Sequential composition of a list of programs. -/
def seqList : List Prog → Prog
  | [] => .skip
  | a :: l => .seq a (seqList l)

/-- The expected charge of a sequence is the sum. -/
theorem ert_seqList (l : List Prog) : ert (seqList l) = (l.map ert).sum := by
  induction l with
  | nil => simp [seqList, ert]
  | cons a l ih => simp [seqList, ert, ih]

/-- Pointwise cheaper charges give a smaller expected charge. -/
theorem ert_mono {f g : ℝ≥0∞ → ℝ≥0∞} (hfg : ∀ x, f x ≤ g x) (P : Prog) :
    ert (P.map f) ≤ ert (P.map g) := by
  induction P with
  | skip => simp [Prog.map, ert]
  | charge c => simpa [Prog.map, ert] using hfg c
  | seq a b iha ihb => simp only [Prog.map, ert]; gcongr
  | flip p hp a b iha ihb => simp only [Prog.map, ert]; gcongr
  | «until» p hp b ih =>
    simp only [Prog.map]
    rw [ert_until_gen, ert_until_gen]
    gcongr

/-- Scaling every charge by `c` scales the expected charge by `c`. -/
theorem ert_scale (c : ℝ≥0∞) (P : Prog) : ert (P.map (c * ·)) = c * ert P := by
  induction P with
  | skip => simp [Prog.map, ert]
  | charge d => simp [Prog.map, ert]
  | seq a b iha ihb => simp only [Prog.map, ert, iha, ihb]; ring
  | flip p hp a b iha ihb => simp only [Prog.map, ert, iha, ihb]; ring
  | «until» p hp b ih =>
    simp only [Prog.map]
    rw [ert_until_gen, ert_until_gen, ih]; ring

end U05W3
