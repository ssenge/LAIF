import Mathlib
import CycA
import CycB
import CycC
import CycD
import CycE
import CycF
import CycG
import CycH
import CycI
import CycJ
/-! # Quantifiers of the cited hypotheses, Theorem 3(b) with bit lengths, Theorem 3(a) step count

**Part A (quantifiers).**  The hypotheses `CycH.Thm21aProb`, `CycJ.Thm21aProbMin`, `CycJ.Thm21aCost`,
`CycI.ThmCc` and `CycI.Cor136c` are kept.  Each is compared with the statement it stands for.
Three points where the earlier form claims more than the cited
statement are corrected in new definitions, with proved implications in both directions:

* `Thm21aProb` and `Thm21aProbMin` assert the output property for every random output `out`, without the
  oracle for `MSIS_{4d,m,q,β}` of success probability at least `δ`, and for all real `β`, `δ`, `q`, while the
  statement has `β ≥ 1`, `β² ∈ ℕ`, `δ ∈ (0,1] ∩ ℚ`, `m ≥ 1` and an integer modulus `q ≥ 2`.  The corrected forms
  `Thm21aProbO` and `Thm21aProbMinO` carry the oracle hypothesis (`Orc`, instantiated by `OracleSucc`) and
  these side conditions (`Thm21Side`).
* `Thm21aCost` bounds the cost on every input; the corrected form `Thm21aCostV` bounds it on the valid inputs.
* `Cor136c` is stated for every rank-two structure `M`; the corrected form `Cor136cG` is stated for the
  structures satisfying a predicate `Gen` (the genuine lattices), and `ThmCcQ` makes the instance of
  `ThmCc` explicit.

**Part B.**  Theorem 3(b) as one theorem: the four rescalings by `ν_c`, the parameter `m*` formed with `k+1`,
and the step and bit-length bounds.

**Part C.**  Theorem 3(a): the step count with a Gaussian sampling oracle, for every conductor `c ≥ 3`, from the
specifications of the cited algorithms.
-/
open Module

namespace CycM

/-! ## A. Corrected hypotheses and bridges -/

/-- The side conditions of Theorem 21: `β ≥ 1` with `β²` an integer, `δ ∈ (0,1]` rational, `m ≥ 1`, and the
modulus `q` an integer at least two. -/
def Thm21Side (β δ q : ℝ) (m : ℕ) : Prop :=
  1 ≤ β ∧ (∃ b : ℕ, β ^ 2 = b) ∧ 0 < δ ∧ δ ≤ 1 ∧ (∃ r : ℚ, δ = r) ∧ 1 ≤ m ∧ (∃ qn : ℕ, 2 ≤ qn ∧ q = qn)

/-- The oracle hypothesis of Theorem 21: on a random instance of `MSIS` the answer `ans ω` is a valid solution
with norm at most `β` with probability at least `δ`. -/
def OracleSucc {Ω R : Type*} [Fintype Ω] (D : CycH.Dist Ω) {m : ℕ} (nrm : (Fin m → R) → ℝ) (β δ : ℝ)
    (ans : Ω → Fin m → R) (Valid : Ω → (Fin m → R) → Prop) : Prop :=
  δ ≤ D.pr (fun ω => Valid ω (ans ω) ∧ nrm (ans ω) ≤ β)

/-- **Cited hypothesis, corrected form** of `CycH.Thm21aProb` ([7, Theorem 10.2] with the changes of the proof
of Theorem 21(a)): under the side conditions and the oracle hypothesis `Orc`, the output is good except with
probability at most `2^{-D}`. -/
def Thm21aProbO {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (Orc : Prop)
    (Dm : CycH.Dist Ω) (ΛF : Submodule ℤ F) (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ)
    (out : Ω → Fin D → F) : Prop :=
  Thm21Side β δ q m → Orc → CycH.Thm21aProb Dm ΛF ηF C β δ D m q out

/-- **Cited hypothesis, corrected form** of `CycJ.Thm21aProbMin` (both properties of Theorem 21(a)). -/
def Thm21aProbMinO {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (Orc : Prop)
    (Dm : CycH.Dist Ω) (ΛF : Submodule ℤ F) (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ)
    (out : Ω → Fin D → F) : Prop :=
  Thm21Side β δ q m → Orc → CycJ.Thm21aProbMin Dm ΛF ηF C β δ D m q out

section Bridge
variable {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Dm : CycH.Dist Ω} {ΛF : Submodule ℤ F} {ηF : ℝ → Submodule ℤ F → ℝ} {C β δ q : ℝ} {D m : ℕ}
  {out : Ω → Fin D → F}

/-- The earlier hypothesis implies the corrected one. -/
theorem thm21aProbO_of_old (Orc : Prop) (h : CycH.Thm21aProb Dm ΛF ηF C β δ D m q out) :
    Thm21aProbO Orc Dm ΛF ηF C β δ D m q out := fun _ _ => h

/-- The corrected hypothesis gives the earlier one under the side conditions and the oracle hypothesis. -/
theorem thm21aProb_of_O {Orc : Prop} (h : Thm21aProbO Orc Dm ΛF ηF C β δ D m q out)
    (hs : Thm21Side β δ q m) (ho : Orc) : CycH.Thm21aProb Dm ΛF ηF C β δ D m q out := h hs ho

theorem thm21aProbMinO_of_old (Orc : Prop) (h : CycJ.Thm21aProbMin Dm ΛF ηF C β δ D m q out) :
    Thm21aProbMinO Orc Dm ΛF ηF C β δ D m q out := fun _ _ => h

theorem thm21aProbMin_of_O {Orc : Prop} (h : Thm21aProbMinO Orc Dm ΛF ηF C β δ D m q out)
    (hs : Thm21Side β δ q m) (ho : Orc) : CycJ.Thm21aProbMin Dm ΛF ηF C β δ D m q out := h hs ho

/-- Both properties give the covering property alone. -/
theorem thm21aProbO_of_min {Orc : Prop} (h : Thm21aProbMinO Orc Dm ΛF ηF C β δ D m q out) :
    Thm21aProbO Orc Dm ΛF ηF C β δ D m q out := by
  intro hs ho hq
  have hm := Dm.pr_mono (E := fun ω => ¬ CycH.GoodOut ΛF ηF C β δ D m (out ω))
    (F := fun ω => ¬ CycJ.GoodOutMin ΛF ηF C β δ D m (out ω)) (fun ω hω hg => hω hg.1)
  exact le_trans hm (h hs ho hq)

end Bridge

/-! ### Transfer with the corrected hypothesis -/

/-- **Theorem 21(c) with the second property, from the corrected hypothesis.**  Same conclusion as
`CycJ.thm21c_prob_min`; the hypothesis is the oracle form `Thm21aProbMinO`, with the oracle hypothesis `Orc` and
the side conditions of Theorem 21 as explicit assumptions. -/
theorem thm21c_prob_min_O {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (hι : ∀ x, ‖ι x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηE : ℝ → Submodule ℤ E → ℝ) (ηF : ℝ → Submodule ℤ F → ℝ)
    (hη : ∀ ε, ∀ L' ≤ Λ, ηF ε (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = ηE ε L')
    (hanti : ∀ ε ε', ε ≤ ε' → ∀ L', ηE ε' L' ≤ ηE ε L') (hnn : ∀ ε L', 0 ≤ ηE ε L')
    {C C' β δ q : ℝ} {m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C)
    (hside : Thm21Side β δ q m)
    (hnd : 2 ≤ Module.finrank ℝ E) (hF : Module.finrank ℝ F = 4 * Module.finrank ℝ E)
    (hq : C * β * Real.sqrt (Module.finrank ℝ E) * Real.log (Module.finrank ℝ E) ≤ q)
    {Ω : Type*} [Fintype Ω] (Dm : CycH.Dist Ω) (out : Ω → Fin (4 * Module.finrank ℝ E) → F)
    (Sfail : Ω → Prop)
    (hS : Dm.pr Sfail ≤ (Module.finrank ℝ E) * (1 / 2 : ℝ) ^ (2 * Module.finrank ℝ E + 1))
    (Orc : Prop) (hOrc : Orc)
    (hA : Thm21aProbMinO Orc Dm ΛF ηF C' β δ (4 * Module.finrank ℝ E) m q out) :
    ∃ vOut : Ω → Fin (Module.finrank ℝ E) → E,
      (∀ ω, ¬ Sfail ω → CycJ.GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) →
        LinearIndependent ℝ (vOut ω) ∧ (∀ j, vOut ω j ∈ Λ) ∧
          CycF.CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C))
            (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ (vOut ω) ∧
          CycJ.ApproxMinima (CycJ.minK (4 * C) β δ (Module.finrank ℝ E) m) Λ (vOut ω)) ∧
      1 - (1 / 2 : ℝ) ^ Module.finrank ℝ E ≤
        Dm.pr (fun ω => ¬ Sfail ω ∧
          CycJ.GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω)) := by
  obtain ⟨hβ, -, hδ0, hδ1, -, hm, -⟩ := id hside
  exact CycJ.thm21c_prob_min π ι hπι hπ hι Λ ΛF hιΛ hπΛ ηE ηF hη hanti hnn hC' hCC hβ hδ0 hδ1 hm hnd hF hq
    Dm out Sfail hS (thm21aProbMin_of_O hA hside hOrc)

/-! ### Cost with valid inputs only -/

section CostV
open CycG

variable {Q O InstA OutA InstC OutC : Type}

/-- **Cited hypothesis, corrected form** of `CycJ.Thm21aCost`: the cost bound of [7, Theorem 10.2] is claimed
for the valid inputs `x` (those satisfying the conditions of Theorem 21(a)) only. -/
def Thm21aCostV (Valid : InstA → Prop) (cA eA : ℕ) (size par : InstA → ℕ) (run : InstA → Prog Q O OutA) :
    Prop :=
  ∀ (x : InstA), Valid x → ∀ (o : Q → O × ℕ), (∀ y, (o y).2 ≤ 1) →
    CycJ.Prog.cost o (run x) ≤ cA * (size x + par x + 1) ^ eA

theorem thm21aCostV_of_old (Valid : InstA → Prop) {cA eA : ℕ} {size par : InstA → ℕ}
    {run : InstA → Prog Q O OutA} (h : CycJ.Thm21aCost cA eA size par run) :
    Thm21aCostV Valid cA eA size par run := fun x _ o ho => h x o ho

theorem thm21aCost_of_V {Valid : InstA → Prop} {cA eA : ℕ} {size par : InstA → ℕ}
    {run : InstA → Prog Q O OutA} (h : Thm21aCostV Valid cA eA size par run) (hv : ∀ x, Valid x) :
    CycJ.Thm21aCost cA eA size par run := fun x o ho => h x (hv x) o ho

/-- **Theorem 21(c), running time, from the corrected hypothesis**: as `CycJ.thm21c_cost`, with the cost bound
of (a) used only at the embedded instances, which are valid. -/
theorem thm21c_cost_V {cA eA cs es ce ee cp ep : ℕ} (ValidA : InstA → Prop) (sizeA parA : InstA → ℕ)
    (sizeC parC : InstC → ℕ) (embed : InstC → InstA) (run : InstA → Prog Q O OutA) (samp proj : InstC → ℕ)
    (post : InstC → OutA → OutC) (hA : Thm21aCostV ValidA cA eA sizeA parA run)
    (hvalid : ∀ x, ValidA (embed x))
    (hsize : ∀ x, sizeA (embed x) ≤ ce * (sizeC x + parC x + 1) ^ ee) (hpar : ∀ x, parA (embed x) ≤ parC x)
    (hs : ∀ x, samp x ≤ cs * (sizeC x + parC x + 1) ^ es) (hp : ∀ x, proj x ≤ cp * (sizeC x + parC x + 1) ^ ep)
    (x : InstC) (o : Q → O × ℕ) (ho : ∀ y, (o y).2 ≤ 1) :
    CycJ.Prog.cost o (CycJ.progC embed run samp proj post x) ≤
      CycJ.costBoundC cs es cA eA ce ee cp ep (sizeC x + parC x) := by
  rw [CycJ.cost_progC]
  have h1 := hA (embed x) (hvalid x) o ho
  have h2 : cA * (sizeA (embed x) + parA (embed x) + 1) ^ eA ≤
      cA * (ce * (sizeC x + parC x + 1) ^ ee + (sizeC x + parC x) + 1) ^ eA := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    have := hsize x; have := hpar x; omega
  unfold CycJ.costBoundC
  have := hs x; have := hp x
  omega

end CostV

/-! ### `Cor136c` and `ThmCc` with explicit quantifiers -/

/-- **Cited hypothesis, corrected form** of `CycI.Cor136c` ([1, Corollary 13.6(c)]): claimed for the rank-two
structures `M` satisfying `Gen` (those that are lattices, as in the cited statement), not for every abstract
structure. -/
def Cor136cG (Gen : CycI.Lat2 → Prop) (M : CycI.Lat2) (filt : Option M.Sub) : Prop :=
  Gen M → CycI.Cor136c M filt

theorem cor136cG_of_old (Gen : CycI.Lat2 → Prop) {M : CycI.Lat2} {filt : Option M.Sub}
    (h : CycI.Cor136c M filt) : Cor136cG Gen M filt := fun _ => h

theorem cor136c_of_G {Gen : CycI.Lat2 → Prop} {M : CycI.Lat2} {filt : Option M.Sub}
    (h : Cor136cG Gen M filt) (hg : Gen M) : CycI.Cor136c M filt := h hg

/-- **Theorem 11(b) from the corrected hypothesis.** -/
theorem thm11b_G (Gen : CycI.Lat2 → Prop) (M : CycI.Lat2) (hg : Gen M) (o : Unit → Option M.Sub × ℕ)
    (h : Cor136cG Gen M (o ()).1) :
    (∀ L, M.Cand L ↔ ((CycI.alg11b M).trace o).res = some L) ∧ (∀ L L', M.Cand L → M.Cand L' → L = L')
      ∧ ((CycI.alg11b M).trace o).qs.length = 1 ∧ ((CycI.alg11b M).trace o).own = 0 ∧
      ((CycI.alg11b M).trace o).osteps = (o ()).2 :=
  CycI.thm11b M o (h hg)

/-- The structures in which two candidates cannot occur. -/
def GenUnique (M : CycI.Lat2) : Prop := ∀ L L', M.Cand L → M.Cand L' → L = L'

/-- Non-vacuity of `Cor136cG` with `GenUnique`: it holds for `latOK` with its filtration, and for `latTwo` with
every filtration (`latTwo` is not in the class), while `Cor136c` fails for `latTwo` for every filtration. -/
theorem cor136cG_content :
    (GenUnique CycI.latOK ∧ Cor136cG GenUnique CycI.latOK (some (1 : Fin 3))) ∧
    (∀ f, Cor136cG GenUnique CycI.latTwo f) ∧ (∀ f, ¬ CycI.Cor136c CycI.latTwo f) := by
  refine ⟨⟨?_, fun _ => CycI.cor136c_inst⟩, fun f hf => absurd hf CycI.latTwo_not_unique,
    CycI.latTwo_no_filt⟩
  intro L L' hL hL'
  have h1 := CycI.cor136c_inst.2 L hL
  have h2 := CycI.cor136c_inst.2 L' hL'
  exact h1.trans h2.symm

/-- The conclusion of `thm11b_G` fails when `Gen` is dropped: for `latTwo` two candidates exist. -/
theorem thm11b_G_needs_gen : ¬ GenUnique CycI.latTwo := CycI.latTwo_not_unique

/-- `ThmCc` over a family of instances: the instance `i` carries its own coefficient, window and conclusion
statements. -/
def ThmCcQ {ι : Type*} (Coef Win Concl : ι → Prop) : Prop :=
  ∀ i, CycI.ThmCc (Coef i) (Win i) (Concl i)

theorem thmCcQ_apply {ι : Type*} {Coef Win Concl : ι → Prop} (h : ThmCcQ Coef Win Concl) (i : ι) (hc : Coef i)
    (hw : Win i) : Concl i := h i hc hw

/-- **Theorem 10(c)** for the instance `i` of a family, from `ThmCcQ`. -/
theorem thm10c_final_Q {ι : Type*} (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) {ν τ b nd : ℝ}
    (hν : 0 < ν) (hτ : 0 < τ) (hnd0 : 0 ≤ nd) (hb : b ≤ ν / τ * Real.sqrt (Fintype.card F / n))
    (hnd : nd ≤ τ * b * Real.sqrt n) {Coef Concl : ι → Prop} (h : ThmCcQ Coef (fun _ => CycI.Lemma129Window F n) Concl)
    (i : ι) (hCoef : Coef i) :
    (nd ≤ ν * Real.sqrt (Fintype.card F) ∧ (nd / ν) ^ n ≤ (Fintype.card F : ℝ) ^ ((n : ℝ) / 2))
      ∧ CycI.Lemma129Window F n ∧ Concl i :=
  CycI.thm10c_final F hn hν hτ hnd0 hb hnd hCoef (h i)

/-- Non-vacuity of `ThmCcQ` and `thm10c_final_Q` (`F = F_2`, one instance, trivial statements), and failure of
the conclusion of an instance when its statement is false and `ThmCc` is not assumed. -/
theorem thmCcQ_content :
    ThmCcQ (ι := Unit) (fun _ => True) (fun _ => True) (fun _ => True) ∧
    ¬ CycI.ThmCc True True False := by
  refine ⟨fun _ _ _ => trivial, fun h => h trivial trivial⟩

/-! ### Non-vacuity of the corrected oracle hypotheses -/

/-- The one-point probability space. -/
def pt : CycH.Dist Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

theorem pt_pr_pos {E : Unit → Prop} (h : E ()) : pt.pr E = 1 := by
  simp [CycH.Dist.pr, pt, h]

theorem pt_pr_neg {E : Unit → Prop} (h : ¬ E ()) : pt.pr E = 0 := by
  simp [CycH.Dist.pr, pt, h]

/-- The standard basis of `ℝ^8` is an output with both properties of Theorem 21(a) for `ℤ^8` (`η ≡ 1`,
`C = β = δ = m = 1`). -/
theorem goodOutMin_std :
    CycJ.GoodOutMin (CycJ.intLat 8) (fun _ _ => (1 : ℝ)) 1 1 1 8 1
      (fun i : Fin 8 => (Pi.single i (1 : ℝ) : Fin 8 → ℝ)) := by
  have hli : LinearIndependent ℝ (fun i : Fin 8 => (Pi.single i (1 : ℝ) : Fin 8 → ℝ)) := by
    have := (Pi.basisFun ℝ (Fin 8)).linearIndependent
    convert this using 1
    funext i
    simp [Pi.basisFun_apply]
  have hK1 : 1 ≤ CycJ.minK 1 1 1 8 1 := CycJ.one_le_minK_content
  refine ⟨⟨hli, fun i => CycJ.single_mem_intLat i, fun a b _ => by simp [Pi.norm_single], ?_⟩, ?_⟩
  · intro L' _ _ x hx
    have hall := CycJ.vecSpan_std_top (n := 8) (N := 8) id Function.surjective_id
      (t := 1 * (1 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ)) (by
        rw [one_mul, one_mul, Real.one_le_sqrt]; norm_num)
    have : x ∈ CycJ.vecSpan (fun i : Fin 8 => (Pi.single i (1 : ℝ) : Fin 8 → ℝ))
        (1 * (1 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ)) := by
      simp only [id] at hall
      rw [hall]; trivial
    simpa [CycJ.vecSpan, one_mul] using this
  · exact CycJ.approxMinima_std' id Function.surjective_id hK1

/-- Non-vacuity: the corrected hypotheses `Thm21aProbMinO` and `Thm21aProbO` hold with a real conclusion
(the output `goodOutMin_std` on `ℤ^8`, `D = 8`, `q = 100`, success probability one), and the side conditions
and the oracle hypothesis hold. -/
theorem thm21aProbMinO_content :
    Thm21Side 1 1 100 1 ∧ OracleSucc pt (fun _ : Fin 1 → ℝ => (0 : ℝ)) 1 1 (fun _ _ => 0) (fun _ _ => True) ∧
    Thm21aProbMinO True pt (CycJ.intLat 8) (fun _ _ => (1 : ℝ)) 1 1 1 8 1 100
      (fun _ i => (Pi.single i (1 : ℝ) : Fin 8 → ℝ)) ∧
    CycJ.Thm21aProbMin pt (CycJ.intLat 8) (fun _ _ => (1 : ℝ)) 1 1 1 8 1 100
      (fun _ i => (Pi.single i (1 : ℝ) : Fin 8 → ℝ)) := by
  have hold : CycJ.Thm21aProbMin pt (CycJ.intLat 8) (fun _ _ => (1 : ℝ)) 1 1 1 8 1 100
      (fun _ i => (Pi.single i (1 : ℝ) : Fin 8 → ℝ)) := by
    intro _
    rw [pt_pr_neg (fun h => h goodOutMin_std)]
    positivity
  refine ⟨⟨le_rfl, ⟨1, by norm_num⟩, one_pos, le_rfl, ⟨1, by norm_num⟩, le_rfl, ⟨100, by norm_num, by norm_num⟩⟩,
    ?_, thm21aProbMinO_of_old _ hold, hold⟩
  unfold OracleSucc
  rw [pt_pr_pos ⟨trivial, by norm_num⟩]

/-- The earlier hypothesis is strictly stronger: with `D = 1`, `q = 2` and the output `0` (not linearly
independent), `Thm21aProbMin` fails, while `Thm21aProbMinO` with an oracle hypothesis that does not hold
(`Orc = False`) is true, with the side conditions satisfied. -/
theorem thm21aProbMin_needs_oracle :
    ¬ CycJ.Thm21aProbMin pt (⊥ : Submodule ℤ ℝ) (fun _ _ => (0 : ℝ)) 1 1 1 1 1 2 (fun _ _ => (0 : ℝ)) ∧
    Thm21aProbMinO False pt (⊥ : Submodule ℤ ℝ) (fun _ _ => (0 : ℝ)) 1 1 1 1 1 2 (fun _ _ => (0 : ℝ)) ∧
    Thm21Side 1 1 2 1 := by
  refine ⟨fun h => ?_, fun _ h => h.elim, ⟨le_rfl, ⟨1, by norm_num⟩, one_pos, le_rfl, ⟨1, by norm_num⟩, le_rfl,
    ⟨2, le_rfl, by norm_num⟩⟩⟩
  have h1 := h (by simp)
  have hn : ¬ CycJ.GoodOutMin (⊥ : Submodule ℤ ℝ) (fun _ _ => (0 : ℝ)) 1 1 1 1 1 (fun _ : Fin 1 => (0 : ℝ)) :=
    fun hg => (hg.1.1.ne_zero 0) rfl
  rw [pt_pr_pos hn] at h1
  norm_num at h1

/-! ## B. Theorem 3(b): rescalings, `m*` with `k+1`, step and bit-length bounds -/

section PartB

/-- The bounds of [1, Theorem B] for module lattices of rank `k` and conductor `c` (`n = φ(c)`, `r = P(c)`) with
input of at most `β` bits: the number of steps is at most `2^{2 C log₂² m*} β^C` and the bit length of the output
is at most `(m* β)^C`, with `m* = mStar C n k r`. -/
def BCost (C n k r β : ℕ) (steps bits : ℕ) : Prop :=
  (steps : ℝ) ≤ (2 : ℝ) ^ (2 * (C : ℝ) * (Real.logb 2 (CycB.mStar C n k r)) ^ 2) * (β : ℝ) ^ (C : ℝ) ∧
    (bits : ℝ) ≤ ((CycB.mStar C n k r : ℝ) * β) ^ (C : ℝ)

theorem mStar_le_succ (C n k r : ℕ) (hn : 1 ≤ n) : CycB.mStar C n k r ≤ CycB.mStar C n (k + 1) r := by
  unfold CycB.mStar
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem mStar_pos (C n k r : ℕ) (hn : 1 ≤ n) : 1 ≤ CycB.mStar C n k r := by
  unfold CycB.mStar
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The bounds for rank `k` imply those for rank `k+1` (`m*` is monotone in the rank). -/
theorem bcost_mono {C n k r β steps bits : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hβ : 1 ≤ β)
    (h : BCost C n k r β steps bits) : BCost C n (k + 1) r β steps bits := by
  obtain ⟨h1, h2⟩ := h
  have hle : (CycB.mStar C n k r : ℝ) ≤ (CycB.mStar C n (k + 1) r : ℝ) := by
    exact_mod_cast mStar_le_succ C n k r hn
  have hm0 : (1 : ℝ) ≤ (CycB.mStar C n k r : ℝ) := by exact_mod_cast mStar_pos C n k r hn
  have hl : Real.logb 2 (CycB.mStar C n k r) ≤ Real.logb 2 (CycB.mStar C n (k + 1) r) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
  have hl0 : 0 ≤ Real.logb 2 (CycB.mStar C n k r) := Real.logb_nonneg (by norm_num) hm0
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hβ0 : (0 : ℝ) ≤ β := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (Real.logb 2 (CycB.mStar C n k r)) ^ 2 ≤ (Real.logb 2 (CycB.mStar C n (k + 1) r)) ^ 2 :=
      pow_le_pow_left₀ hl0 hl 2
    nlinarith
  · exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hle hβ0) hC0

/-- Theorem 3(b), bounds of the number of steps and of the bit length of the output with `m*` formed with `k+1`:
if the calls for the canonical filtrations of rank `k` and `k+1` satisfy `BCost` with their own `m*`, then the
maximum of their steps and of their output bit lengths satisfies `BCost` with `m* = mStar C n (k+1) r`. -/
theorem bcost_max {C n k r β s1 b1 s2 b2 : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) (hβ : 1 ≤ β)
    (h1 : BCost C n k r β s1 b1) (h2 : BCost C n (k + 1) r β s2 b2) :
    BCost C n (k + 1) r β (max s1 s2) (max b1 b2) := by
  have h1' := bcost_mono hC hn hβ h1
  refine ⟨?_, ?_⟩
  · rcases max_choice s1 s2 with h | h <;> rw [h]
    · exact h1'.1
    · exact h2.1
  · rcases max_choice b1 b2 with h | h <;> rw [h]
    · exact h1'.2
    · exact h2.2

/-- **Theorem 3(b), assembled.**  Let `c ≥ 3`, `n = φ(c)`, `r = P(c)`, `ν = ν_c` (so `0 < ν ≤ 1`).  Then:

1. (part (a) of [1, Theorem B]) for every rational `γ > 1` with `γ ν > 2` and every `ndmin > 0` there is a radius
   `ρ` with `ρ² ∈ ℚ`, `ndmin/γ ≤ ρ` and `2ρ/ν < ndmin`;
2. (part (b)) a vector of norm at most `Φ λ/(κ ν)` (`κ ≥ 1`) has norm at most `(Φ/ν) λ`;
3. (part (c)) the radius window `½ κ^{-1/2} ν α ≤ ϱ < ½ ν α` is nonempty for `κ > 1`, and `½ κ^{-1/2} ν α ≤ ϱ`
   gives `α/κ ≤ 2ϱ/ν`;
4. (part (d)) `ς ≥ ς_ε ηdet/ν` gives `ς_ε ηdet ≤ ν ς`;
5. the step count and the output bit length of the two canonical filtrations of ranks `k` and `k+1` (the second
   is the one used for the embedding lattice) are at most `2^{2 C log₂² m*} β^C` and `(m* β)^C` with `m*`
   formed with `k+1`, from the corresponding bounds for ranks `k` and `k+1` (the bounds of [1, Theorem B] with
   the cited hypothesis `BCost` for each rank). -/
theorem thm3b (C : ℕ) (hC : 1 ≤ C) (c : ℕ) (hc : 3 ≤ c) (k β : ℕ) (hβ : 1 ≤ β) {s1 b1 s2 b2 : ℕ}
    (h1 : BCost C c.totient k (CycE.bigP c) β s1 b1) (h2 : BCost C c.totient (k + 1) (CycE.bigP c) β s2 b2) :
    (0 < CycE.nu c ∧ CycE.nu c ≤ 1) ∧
    (∀ (γ : ℚ), 1 < γ → 2 < (γ : ℝ) * CycE.nu c → ∀ ndmin : ℝ, 0 < ndmin →
      ∃ ρ : ℝ, 0 < ρ ∧ (∃ q : ℚ, ρ ^ 2 = q) ∧ ndmin / γ ≤ ρ ∧ 2 / CycE.nu c * ρ < ndmin) ∧
    (∀ {Φ lam κ x : ℝ}, 1 ≤ κ → 0 ≤ Φ → 0 ≤ lam → x ≤ Φ * lam / (κ * CycE.nu c) →
      x ≤ Φ / CycE.nu c * lam) ∧
    (∀ {κ α : ℝ}, 1 < κ → 0 < α → ∃ ϱ, 1 / 2 * (Real.sqrt κ)⁻¹ * CycE.nu c * α ≤ ϱ ∧
      ϱ < 1 / 2 * CycE.nu c * α) ∧
    (∀ {κ α ϱ : ℝ}, 1 ≤ κ → 0 ≤ α → 1 / 2 * (Real.sqrt κ)⁻¹ * CycE.nu c * α ≤ ϱ →
      α / κ ≤ 2 * ϱ / CycE.nu c) ∧
    (∀ {ςε ηd ς : ℝ}, ς ≥ ςε * ηd / CycE.nu c → ςε * ηd ≤ CycE.nu c * ς) ∧
    BCost C c.totient (k + 1) (CycE.bigP c) β (max s1 s2) (max b1 b2) := by
  have hn : 1 ≤ c.totient := Nat.totient_pos.2 (by omega)
  have hν := CycE.nu_pos c
  refine ⟨⟨hν, CycE.nu_le_one c⟩, ?_, ?_, ?_, ?_, ?_, bcost_max hC hn hβ h1 h2⟩
  · intro γ hγ h2' ndmin hnd
    exact CycG.theorem3b_radius γ hγ c hc h2' ndmin hnd
  · intro Φ lam κ x hκ hΦ hl hx
    exact CycI.thm3b_b_scale hν hκ hΦ hl hx
  · intro κ α hκ hα
    exact CycI.thm3b_c_window_nonempty hκ hα hν
  · intro κ α ϱ hκ hα hlo
    exact CycI.thm3b_c_ratio hκ hα hν hlo
  · intro ςε ηd ς h
    exact CycI.thm3b_d_width hν h

/-- Non-vacuity of `thm3b`: for `c = 3`, `k = 1`, `β = 1`, `C = 1` the hypotheses `BCost` hold with `0` steps and
`0` bits, so the conclusion is available. -/
theorem thm3b_content :
    BCost 1 (Nat.totient 3) 1 (CycE.bigP 3) 1 0 0 ∧ BCost 1 (Nat.totient 3) 2 (CycE.bigP 3) 1 0 0 ∧
    (0 < CycE.nu 3 ∧ CycE.nu 3 ≤ 1) := by
  have hb : ∀ k, BCost 1 (Nat.totient 3) k (CycE.bigP 3) 1 0 0 := fun k => ⟨by simp <;> positivity, by simp <;> positivity⟩
  exact ⟨hb 1, hb 2, CycE.nu_pos 3, CycE.nu_le_one 3⟩

/-- The bit-length bound is a real restriction: for `C = n = k = r = β = 1` one has `m* = 2^20`, so an output of
`10^9` bits violates `BCost`. -/
theorem bcost_fails_large_bits : ¬ BCost 1 1 1 1 1 0 (10 ^ 9) := by
  intro h
  have := h.2
  unfold CycB.mStar at this
  norm_num at this

end PartB

/-! ## C. Theorem 3(a): the step count with a Gaussian sampling oracle -/

section PartC
open CycG

/-- Number of levels `t` and the degree chain `D` of `Q(ζ_c)^+` with prime steps at most `P(c)` and
`D t = φ(c)` (`CycG.exists_degChain_smooth`); the tower of the algorithms of conductor `c` has levels
`0, ..., t + 1`. -/
noncomputable def chainData (c : ℕ) : Σ' (t : ℕ) (D : ℕ → ℕ), Prop :=
  if h : 1 ≤ c then ⟨(exists_degChain_smooth c h).choose, (exists_degChain_smooth c h).choose_spec.choose, True⟩
  else ⟨0, fun _ => 0, True⟩

/-- Number of levels below the outer level. -/
noncomputable def levels (c : ℕ) : ℕ := (chainData c).1

/-- The degree chain. -/
noncomputable def chainDeg (c : ℕ) : ℕ → ℕ := (chainData c).2.1

theorem levels_spec {c : ℕ} (hc : 1 ≤ c) :
    DegChain (CycE.bigP c) (levels c) (chainDeg c) ∧ chainDeg c (levels c) = c.totient := by
  have := (exists_degChain_smooth c hc).choose_spec.choose_spec
  simpa [levels, chainDeg, chainData, hc] using this

/-- **Cited hypothesis** (the algorithms of [1, Theorem A, Proposition 23.5(a), Lemma 23.6, Theorem 14.1] with the
changes of the proof of Theorem 3(a)): for every conductor `c ≥ 3` and rank `k`, the tower `Tw c k` has a base
algorithm and rank-two levels (with `m* = mStar C n 0 r`) and an outer level (with `m* = mStar C n k r`) meeting
their specifications with the constant `m*^C1`, where `n = φ(c)` and `r = P(c)`.  Each step of a level counts the
calls to the Gaussian sampling oracle as steps. -/
def FamilyThm3 (Tw : ℕ → ℕ → Tower) (C C1 : ℕ) : Prop :=
  ∀ c k : ℕ, 3 ≤ c →
    BaseSpec (Tw c k) (CycB.mStar C c.totient 0 (CycE.bigP c) ^ C1) ∧
    (∀ i < levels c, StepSpec (Tw c k) i (CycB.mStar C c.totient 0 (CycE.bigP c) ^ C1)
      (CycB.mStar C c.totient 0 (CycE.bigP c) ^ C1) (CycB.mStar C c.totient 0 (CycE.bigP c) ^ C1)) ∧
    StepSpec (Tw c k) (levels c) (CycB.mStar C c.totient k (CycE.bigP c) ^ C1)
      (CycB.mStar C c.totient k (CycE.bigP c) ^ C1) (CycB.mStar C c.totient k (CycE.bigP c) ^ C1)

/-- **Theorem 3(a), step count with a Gaussian sampling oracle.**  For every conductor `c ≥ 3`, rank `k` and
input of size at most `β ≥ 1`, with `n = φ(c)`, `r = P(c)` and `m* = mStar C n k r = ⌈(2n)^{C(k+r)²} 2^{C(k+r)⁴}⌉`:
the output of the composed algorithm is correct, and the number of steps (sampling oracle calls counted as
steps) is at most `2^{4C1 log₂(2n) log₂ m*} (m* β)^{4C1}` and at most `2^{8 C1 log₂² m*} β^{4C1}`.  The quantum
implementation of the sampling oracle is not part of the statement. -/
theorem thm3a_steps (Tw : ℕ → ℕ → Tower) (C C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1) (hF : FamilyThm3 Tw C C1)
    (c k : ℕ) (hc : 3 ≤ c) (x : (Tw c k).Inst (levels c + 1)) (β : ℕ) (hβ : 1 ≤ β)
    (hx : (Tw c k).Sz (levels c + 1) x ≤ β) :
    (Tw c k).Good (levels c + 1) x ((Tw c k).solve (levels c + 1) x).1 ∧
    (((Tw c k).solve (levels c + 1) x).2 : ℝ) ≤
      (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * (c.totient : ℝ)) *
        Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c))) *
        ((CycB.mStar C c.totient k (CycE.bigP c) : ℝ) * β) ^ (4 * (C1 : ℝ)) ∧
    (((Tw c k).solve (levels c + 1) x).2 : ℝ) ≤
      (2 : ℝ) ^ (2 * (4 * (C1 : ℝ)) * (Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c))) ^ 2) *
        (β : ℝ) ^ (4 * (C1 : ℝ)) := by
  obtain ⟨hB, hIn, hOut⟩ := hF c k hc
  obtain ⟨hch, hDt⟩ := levels_spec (c := c) (by omega)
  exact theorem3_algorithm (Tw c k) C k C1 (CycE.bigP c) (levels c) (chainDeg c)
    (by have := CycE.bigP_ge_two (c := c) (by omega); omega) hC hC1 c.totient
    (Nat.totient_pos.2 (by omega)) hch hDt hB hIn hOut x β hβ hx

theorem idTower_family (C C1 : ℕ) (hC1 : 1 ≤ C1) : FamilyThm3 (fun _ _ => idTower) C C1 := by
  intro c k hc
  have hn : 1 ≤ c.totient := Nat.totient_pos.2 (by omega)
  have hM : ∀ k', 1 ≤ CycB.mStar C c.totient k' (CycE.bigP c) ^ C1 := fun k' =>
    Nat.one_le_pow _ _ (mStar_pos C c.totient k' _ hn)
  exact ⟨idTower_base.mono (hM 0), fun i _ => (idTower_step i).mono (hM 0) (hM 0) (hM 0),
    (idTower_step _).mono (hM k) (hM k) (hM k)⟩

/-- Non-vacuity of `thm3a_steps`: the hypothesis `FamilyThm3` holds for the identity tower, and the conclusion
gives its (trivial) correctness for `c = 3`. -/
theorem thm3a_steps_content :
    FamilyThm3 (fun _ _ => idTower) 1 1 ∧
    idTower.Good (levels 3 + 1) 0 (idTower.solve (levels 3 + 1) 0).1 := by
  refine ⟨idTower_family 1 1 le_rfl, ?_⟩
  exact (thm3a_steps (fun _ _ => idTower) 1 1 le_rfl le_rfl (idTower_family 1 1 le_rfl) 3 1 le_rfl
    (0 : ℕ) 1 le_rfl (by simp)).1

/-- Without the specification of the base algorithm the family hypothesis fails: the tower whose base algorithm
adds one violates `BaseSpec` for every constant, hence `FamilyThm3` and the conclusion of `thm3a_steps`
(the outputs are not correct at level `1`, `CycG.content_chain_induction`). -/
theorem family_fails_bad_base (C C1 : ℕ) : ¬ FamilyThm3 (fun _ _ => badBase) C C1 := by
  intro h
  have := (h 3 1 le_rfl).1 0
  simp [badBase, idTower] at this

end PartC

end CycM
