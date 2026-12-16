import Mathlib
import MlweC
import MlweD
/-! Theorem 5(b), transfer through a summand (Lemma 25).

Statements.
Model.  A module lattice is an abelian group `V` with a norm function, the smoothing scale `eta`,
the rank `d` and the bit length `ℓ`.  A reduction `Found L F` outputs a finite set of vectors of
norm at most `F * eta` that generates the lattice.  `RedM c P F` says this for every lattice with
parameters `P`; `RedGM IsG c P F` says it for every lattice given by a Gram matrix (the class
`IsG`).  A lattice is a summand of another if there are additive maps `ι : G → L` and `prj : L → G`
with `prj ∘ ι = id`, `ι` an isometry and `prj` not increasing the norm.
* `Lemma25Algebra`        the algebraic content of Lemma 25 (source `CycF.lemma25` of the topic
                          `cyclotomic-conductors-module-lattices`): a Gram lattice is a summand of
                          a lattice `Λ^4` of rank `4d` and bit length `lp P`.  Hypothesis.
* `lemma25Transfer_model` `Lemma25Transfer RedM (RedGM IsG) lp` from `Lemma25Algebra`.
* `lpPoly_pow`            `LpPoly` instance, `lp P = ℓ^e`, `c_0 = e`.
* `thm5b_model`           Theorem 5(b) for the model, from Theorem 5(a) and `Lemma25Algebra`.
Non-vacuity: `lemma25Algebra_nonvac`, `monoRedM`, `thm5b_model_inputs_nonvac`;
the hypothesis cannot be dropped: `transfer_fails_without_algebra`.
-/
open Real MlweC

namespace MlweF

/-- A module lattice in the model: an abelian group with a norm, smoothing scale, rank, bit length. -/
structure Lat where
  V : Type
  [add : AddCommGroup V]
  norm : V → ℝ
  eta : ℝ
  eta_nonneg : 0 ≤ eta
  d : ℕ
  ℓ : ℕ

attribute [instance] Lat.add

/-- Output of a reduction within the factor `F`: a finite generating set of vectors of norm at
most `F * eta` (`F ≥ 0`). -/
def Found (L : Lat) (F : ℝ) : Prop :=
  0 ≤ F ∧ ∃ S : Finset L.V, (∀ v ∈ S, L.norm v ≤ F * L.eta) ∧ AddSubgroup.closure (S : Set L.V) = ⊤

/-- Lattices with parameters `P`: rank `d`, bit length `ℓ`, and a generating set of norm at most
`eta` (the scale is normalised so that the lattice is generated below the smoothing scale). -/
def Inst (P : Par) (L : Lat) : Prop :=
  L.d = P.d ∧ L.ℓ = P.ℓ ∧
    ∃ S : Finset L.V, (∀ v ∈ S, L.norm v ≤ L.eta) ∧ AddSubgroup.closure (S : Set L.V) = ⊤

/-- The reduction for lattices with parameters `P` (output exists for every instance). -/
def RedM (_c : ℕ) (P : Par) (F : ℝ) : Prop := ∀ L : Lat, Inst P L → Found L F

/-- The reduction for Gram-matrix lattices of the class `IsG`. -/
def RedGM (IsG : ℕ → Par → Lat → Prop) (c : ℕ) (P : Par) (F : ℝ) : Prop :=
  ∀ G : Lat, IsG c P G → Found G F

/-- `G` is a summand of `L`: maps `ι`, `prj` with `prj ∘ ι = id`, `ι` an isometry, `prj` norm
non-increasing, and the smoothing scale of `L` at most that of `G`. -/
structure Summand (G L : Lat) where
  ι : G.V →+ L.V
  prj : L.V →+ G.V
  prj_emb : ∀ x, prj (ι x) = x
  emb_norm : ∀ x, L.norm (ι x) = G.norm x
  prj_norm : ∀ v, G.norm (prj v) ≤ L.norm v
  eta_le : L.eta ≤ G.eta

/-- **Lemma 25, algebraic content** (source: `CycF.lemma25`, topic
`cyclotomic-conductors-module-lattices`): for `4d ≤ k`, every Gram-matrix lattice is a summand of a
lattice `Λ^4` with parameters `par4 P (lp P)`. -/
def Lemma25Algebra (IsG : ℕ → Par → Lat → Prop) (lp : Par → ℕ) : Prop :=
  ∀ c P, Cond c P → 4 * P.d ≤ P.k → ∀ G, IsG c P G →
    ∃ L4, Inst (par4 P (lp P)) L4 ∧ Nonempty (Summand G L4)

/-- A found set projects to a found set. -/
lemma found_of_summand {G L : Lat} (s : Summand G L) {F : ℝ} (h : Found L F) : Found G F := by
  classical
  obtain ⟨hF, S, hS, hc⟩ := h
  refine ⟨hF, S.image s.prj, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    calc G.norm (s.prj u) ≤ L.norm u := s.prj_norm u
      _ ≤ F * L.eta := hS u hu
      _ ≤ F * G.eta := mul_le_mul_of_nonneg_left s.eta_le hF
  · have hsurj : Function.Surjective s.prj := fun x => ⟨s.ι x, s.prj_emb x⟩
    rw [Finset.coe_image, ← AddMonoidHom.map_closure, hc, AddSubgroup.map_top_of_surjective _ hsurj]

/-- **The transfer of Lemma 25**, proved in the model. -/
theorem lemma25Transfer_model {IsG : ℕ → Par → Lat → Prop} {lp : Par → ℕ}
    (h : Lemma25Algebra IsG lp) : Lemma25Transfer RedM (RedGM IsG) lp := by
  intro c P F hc hk hred G hG
  obtain ⟨L4, hI, ⟨s⟩⟩ := h c P hc hk G hG
  exact found_of_summand s (hred L4 hI)

/-- `RedM` is monotone in the factor. -/
lemma monoRedM : MonoRed RedM := by
  intro c P F F' hF h L hL
  obtain ⟨h0, S, hS, hc⟩ := h L hL
  obtain ⟨hF0, _⟩ := h L hL
  refine ⟨le_trans hF0 hF, S, fun v hv => (hS v hv).trans ?_, hc⟩
  exact mul_le_mul_of_nonneg_right hF L.eta_nonneg

/-- The bit length of `Λ^4` is polynomial: `lp P = ℓ^e` satisfies `LpPoly` with `c_0 = e`. -/
lemma lpPoly_pow (e : ℕ) : LpPoly (fun P => P.ℓ ^ e) (e : ℝ) := by
  intro P hP
  have hl : 1 ≤ P.ℓ := hP.2.2.2.2.2.1
  refine ⟨Nat.one_le_pow _ _ hl, ?_⟩
  push_cast
  rw [Real.log_pow]

/-- **Theorem 5(b)** in the model: from Theorem 5(a) for `RedM` and `Lemma25Algebra`
(with `lp P = ℓ^e`, `e ≥ 1`). -/
theorem thm5b_model {IsG : ℕ → Par → Lat → Prop} {e : ℕ} (he : 1 ≤ e)
    (hA : Lemma25Algebra IsG (fun P => P.ℓ ^ e)) (h5 : Thm5aStmt RedM) :
    Thm5bStmt (RedGM IsG) :=
  thm5b_of_a monoRedM (by exact_mod_cast he) (lpPoly_pow e) (lemma25Transfer_model hA) h5

/-! ## Non-vacuity -/

/-- The trivial lattice `ℤ` with the absolute value, smoothing scale `1`, rank `d`, bit length `ℓ`. -/
@[reducible] def triv (d ℓ : ℕ) : Lat where
  V := ℤ
  norm := fun x => |(x : ℝ)|
  eta := 1
  eta_nonneg := zero_le_one
  d := d
  ℓ := ℓ

/-- The identity summand. -/
def Summand.refl' (G : Lat) : Summand G G where
  ι := AddMonoidHom.id _
  prj := AddMonoidHom.id _
  prj_emb := fun _ => rfl
  emb_norm := fun _ => rfl
  prj_norm := fun _ => le_rfl
  eta_le := le_rfl

/-- The class of Gram lattices that are summands of an instance of `Λ^4`. -/
def IsGsum (lp : Par → ℕ) (_c : ℕ) (P : Par) (G : Lat) : Prop :=
  ∃ L4, Inst (par4 P (lp P)) L4 ∧ Nonempty (Summand G L4)

/-- The algebra hypothesis is satisfiable: it holds for `IsGsum`, and this class is nonempty
for every parameter set (the lattice `ℤ`). -/
lemma lemma25Algebra_nonvac (lp : Par → ℕ) :
    Lemma25Algebra (IsGsum lp) lp ∧
      ∀ (c : ℕ) (P : Par), ∃ G : Lat, IsGsum lp c P G := by
  refine ⟨fun c P _ _ G hG => hG, fun c P => ?_⟩
  refine ⟨triv (par4 P (lp P)).d (par4 P (lp P)).ℓ,
    triv (par4 P (lp P)).d (par4 P (lp P)).ℓ, ⟨rfl, rfl, ({1} : Finset ℤ), ?_, ?_⟩, ⟨Summand.refl' _⟩⟩
  · intro v hv
    have hv' : v = (1 : ℤ) := Finset.mem_singleton.1 hv
    subst hv'; simp [triv]
  · show AddSubgroup.closure (((({1} : Finset ℤ)) : Set ℤ)) = ⊤
    rw [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure]
    ext x; simp [AddSubgroup.mem_zmultiples_iff]

/-- Both inputs of `thm5b_model` are consistent for the model: `RedM` is nontrivial (monotone,
and for large `C` it holds on instances), `Lemma25Algebra` holds for `IsGsum`. -/
lemma thm5b_model_inputs_nonvac :
    Lemma25Algebra (IsGsum (fun P => P.ℓ ^ 1)) (fun P => P.ℓ ^ 1) ∧ MonoRed RedM :=
  ⟨(lemma25Algebra_nonvac _).1, monoRedM⟩

/-- Without the algebraic hypothesis the transfer fails: for the class of lattices with smoothing
scale `0` and a nonzero vector, `RedM` holds for the parameters `par4 P ℓ` (factor `1`), but
`RedGM` fails. -/
lemma transfer_fails_without_algebra :
    ∃ (IsG : ℕ → Par → Lat → Prop) (lp : Par → ℕ),
      LpPoly lp 1 ∧ ¬ Lemma25Transfer RedM (RedGM IsG) lp := by
  let Gbad : Lat := { (triv 1 1) with eta := 0, eta_nonneg := le_rfl }
  refine ⟨fun _ _ G => G = Gbad, fun P => P.ℓ, ?_, ?_⟩
  · intro P hP; exact ⟨hP.2.2.2.2.2.1, by simp⟩
  · intro hT
    let P : Par := ⟨2, 1, 4, 1, 2, 1, 1/2, 1/2⟩
    have hc : Cond 3 P := by
      refine ⟨le_rfl, ?_, ?_⟩
      · show 2 = Nat.totient 3
        decide
      · unfold Basic; norm_num [Par.n, P]
    have hk : 4 * P.d ≤ P.k := by simp [P]
    have hred : RedM 3 (par4 P ((fun P => P.ℓ) P)) 1 := by
      intro L ⟨_, _, S, hS, hc⟩
      exact ⟨zero_le_one, S, fun v hv => by simpa using hS v hv, hc⟩
    obtain ⟨h0, S, hS, hcl⟩ := hT 3 P 1 hc hk hred Gbad rfl
    have hz : ∀ v ∈ S, (v : ℤ) = 0 := by
      intro v hv
      have := hS v hv
      have h2 : |((v : ℤ) : ℝ)| ≤ 1 * 0 := this
      have h3 : |((v : ℤ) : ℝ)| = 0 := le_antisymm (by simpa using h2) (abs_nonneg _)
      exact_mod_cast abs_eq_zero.1 h3
    have hle : AddSubgroup.closure (S : Set Gbad.V) ≤ ⊥ := by
      rw [AddSubgroup.closure_le]; intro v hv; simpa using hz v hv
    have h1 : (1 : Gbad.V) ∈ AddSubgroup.closure (S : Set Gbad.V) := by
      rw [hcl]; trivial
    have := hle h1
    simp at this

#print axioms lemma25Transfer_model
#print axioms thm5b_model
#print axioms lpPoly_pow
#print axioms lemma25Algebra_nonvac
#print axioms transfer_fails_without_algebra

end MlweF
