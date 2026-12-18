import U11L8_Slot

/-!
# Lemma 8, one residue in Chinese remainder coordinates

For a split prime the decomposition in `U11L8_Crt` and `U11L8.slots_crt`
identifies the ring with a product of fields. In the coordinates of
`MlweI.Alg8`, both the ring and its dual modulo q have slot space U → F.
The map ι represents division by q into the torus. The ideal I_S has
image range (mask S), and the product omitting j has image the j axis.

`MlweH1` gives the substitution formula `transP_eq`, the change of
variables `phiC` preserving the run weights, and the two hybrid laws
`exp_correct` and `exp_incorrect`. The residue map `clsF` is injective
by `MlweH3c`. The formula below allows every lift of a residue. The
joint law retains the multipliers, and multiplication on the j axis
depends only on the j coordinate of the rotated difference.

Lean: cost model with named primitive costs. One input sample and one
copy of the advice of the distinguisher are the primitives. A residue
run has m samples and one copy. The algebraic identities have no cost
parameters.
-/

open MlweH MlweI
open scoped Pointwise

namespace U11R

section Slots

variable {U F : Type} [DecidableEq U] [Field F]

/-- The common image of the two quotients supported at j. -/
def axis (F : Type) [Zero F] (j : U) : Set (U → F) :=
  Set.range (fun w : F => (Pi.single j w : U → F))

lemma axis_card [Fintype F] (j : U) : (axis F j).ncard = Fintype.card F := by
  have hinj : Function.Injective (fun w : F => (Pi.single j w : U → F)) :=
    Pi.single_injective (M := fun _ : U => F) j
  exact (Set.ncard_range_of_injective hinj).trans Nat.card_eq_fintype_card

/-- Adding the j axis to the image of I_S gives the image of I_{S ∪ {j}}. -/
lemma axis_add_mask [CommGroup U] [Fintype U] [Fintype F] [DecidableEq F]
    (S : Finset U) (j : U) (hj : j ∉ S) :
    axis F j + Set.range (mask (F := F) S) = Set.range (mask (F := F) (insert j S)) := by
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨Function.update y j w, (mask_insert_update S j hj y w).trans (add_comm _ _)⟩
  · rintro ⟨y, rfl⟩
    refine ⟨Pi.single j (y j), ⟨y j, rfl⟩, mask S y, ⟨y, rfl⟩, ?_⟩
    rw [add_comm, ← mask_insert_update S j hj, Function.update_eq_self]

lemma axis_annihilated (j : U) (d : U → F) (hd : d j = 0) :
    ∀ v ∈ axis F j, v * d = 0 := by
  rintro _ ⟨w, rfl⟩
  rw [← Pi.single_mul_left, hd, mul_zero, Pi.single_zero]

lemma axis_bijective (j : U) (d : U → F) (hd : d j ≠ 0) :
    Set.BijOn (fun v => v * d) (axis F j) (axis F j) := by
  have hb := mulRight_bijective₀ (d j) hd
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨w * d j, Pi.single_mul_left (f := d) (i := j) w⟩
  · rintro _ ⟨w, rfl⟩ _ ⟨z, rfl⟩ h
    have he : w * d j = z * d j := by
      simpa only [Pi.mul_apply, Pi.single_eq_same] using congrFun h j
    have hw : w = z := hb.1 he
    rw [hw]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb.2 z
    exact ⟨Pi.single j w, ⟨w, rfl⟩, (Pi.single_mul_left (f := d) (i := j) w).symm⟩

/-- Equality of sums for every test is equality of laws under the uniform
choice of w, since both sums have the same normalizing factor 1/q. -/
def UniformProduct [Fintype F] (j : U) (d : U → F) : Prop :=
  ∀ G : (U → F) → ℝ, (∑ w : F, G (Pi.single j w * d)) = ∑ w : F, G (Pi.single j w)

lemma axis_uniform [Fintype F] (j : U) (d : U → F) (hd : d j ≠ 0) :
    UniformProduct j d := by
  intro G
  simp only [← Pi.single_mul_left]
  exact Equiv.sum_comp (Equiv.mulRight₀ (d j) hd) (fun w => G (Pi.single j w))

end Slots

variable {c q k : ℕ} (A : Alg8 c q)

/-- A lift r of g gives the same product with v as g in slot j.
The output offset is y − v σ_t(s_l − r). -/
def Substitution (t j : A.U) (l : Fin k) (g : A.F) (r : A.U → A.F)
    (S : Finset A.U) (s : Fin k → A.U → A.F) : Prop :=
  ∀ (w : A.F) (s' a : Fin k → A.U → A.F) (e : A.T) (y : A.U → A.F),
    let v : A.U → A.F := Pi.single j w
    let a' := (fun b => σV t (a b)) + eVec l j w
    v * σV t r = Pi.single j (w * g) ∧
    transP A.σ A.ι t j l g S s' a (A.ι (ip a s) + e) w y =
      (a', A.ι (ip a' ((fun b => σV t (s b)) + s')) + A.σ t e +
        A.ι (mask S y - v * σV t (s l - r)))

lemma substitution (t j : A.U) (l : Fin k) (g : A.F) (r : A.U → A.F)
    (S : Finset A.U) (s : Fin k → A.U → A.F) (hr : σV t r j = g) :
    Substitution A t j l g r S s := by
  intro w s' a e y
  have hv : (Pi.single j w : A.U → A.F) * σV t r = Pi.single j (w * g) := by
    rw [← Pi.single_mul_left, hr]
  refine ⟨hv, ?_⟩
  rw [transP_eq A.σ A.ι A.hσ, ← hv, σV_sub, mul_sub]
  apply Prod.ext
  · rfl
  · simp only [map_add, map_sub]
    abel

/-- The transformed secret, the entire array of transformed public
vectors and the retained slot values have their original product law. -/
def JointUniform (m : ℕ) (α : ℝ) (t j : A.U) (l : Fin k)
    (s : Fin k → A.U → A.F) : Prop :=
  ∀ G : (Fin k → A.U → A.F) → (Fin m → Fin k → A.U → A.F) → (Fin m → A.F) → ℝ,
    (∑ x : QR A.F A.U A.T k m, wR (A.ν α) k m x *
      G ((fun b => σV t (s b)) + x.1)
        (fun i => (fun b => σV t ((x.2 i).1.1 b)) + eVec l j (x.2 i).2.1)
        (fun i => (x.2 i).2.1)) =
    ∑ x : QR A.F A.U A.T k m, wR (A.ν α) k m x *
      G x.1 (fun i => (x.2 i).1.1) (fun i => (x.2 i).2.1)

lemma joint_uniform (m : ℕ) (α : ℝ) (t j : A.U) (l : Fin k)
    (s : Fin k → A.U → A.F) : JointUniform A m α t j l s := by
  intro G
  let H := fun x : QR A.F A.U A.T k m =>
    G x.1 (fun i => (x.2 i).1.1) (fun i => (x.2 i).2.1)
  have hi := phiC_inj k m A.σ t j l s
  let E := Equiv.ofBijective _ ⟨hi, Finite.injective_iff_surjective.1 hi⟩
  change _ = ∑ x : QR A.F A.U A.T k m, wR (A.ν α) k m x * H x
  rw [← Equiv.sum_comp E (fun x => wR (A.ν α) k m x * H x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (fun b => b * H (E x))
    (wR_phiC (σ := A.σ) (k := k) (m := m) (A.ν α) (A.hνσ α) t j l s x).symm

/-- The law of all m outputs equals H(B) for every real test on instances. -/
def HybridLaw (m : ℕ) (α : ℝ) (S B : Finset A.U) (t j : A.U) (l : Fin k)
    (g : A.F) (s : Fin k → A.U → A.F) : Prop :=
  ∀ G : Dx A k m → ℝ,
    (∑ x : QR A.F A.U A.T k m, wR (A.ν α) k m x * G (instP A.σ A.ι S t j l g s m x)) =
    ∑ x : QR A.F A.U A.T k m, wR (A.ν α) k m x * G (instV A.ι B m x)

/-- All residue tables have unique preimages. For a class g at u and
any representative r, the rotated difference d selects the hybrid law
according to whether d vanishes at j. -/
def Residue (k m : ℕ) (α : ℝ) : Prop :=
  (∃ order : Fin (Nat.totient c) ≃ A.U,
    Function.Bijective (clsF (F := A.F) (k := k) order)) ∧
  ∀ (s : Fin k → A.U → A.F) (l : Fin k) (u j : A.U) (S : Finset A.U), j ∉ S →
    ∀ (g : A.F) (r : A.U → A.F), r u = g →
    let t := j * u⁻¹
    let d := σV t (s l - r)
    Substitution A t j l g r S s ∧
    JointUniform A m α t j l s ∧
    (axis A.F j).ncard = q ∧
    axis A.F j + Set.range (mask (F := A.F) S) =
      Set.range (mask (F := A.F) (insert j S)) ∧
    d j = s l u - g ∧
    (g = s l u → d j = 0 ∧ (∀ v ∈ axis A.F j, v * d = 0) ∧
      HybridLaw A m α S S t j l g s) ∧
    (g ≠ s l u → d j ≠ 0 ∧ Set.BijOn (fun v => v * d) (axis A.F j) (axis A.F j) ∧
      UniformProduct j d ∧ HybridLaw A m α S (insert j S) t j l g s)

/-- Lemma 8, one residue. The split slot decomposition is part of the
algebra, so the identities apply at every noise rate and sample count. -/
theorem lemma8_residue (hc : 3 ≤ c) (hq : q.Prime) (k m : ℕ) (α : ℝ) :
    Residue A k m α := by
  obtain ⟨order⟩ := A.he hc
  refine ⟨⟨order, clsF_inj order, ?_⟩, ?_⟩
  · intro table
    refine ⟨fun l u => table (order.symm u) l, ?_⟩
    funext a l
    simp [clsF]
  intro s l u j S hj g r hr
  let t := j * u⁻¹
  let d := σV t (s l - r)
  have ht : t * u = j := by simp [t]
  have hu : t⁻¹ * j = u := by rw [← ht]; group
  have hrg : σV t r j = g := by simp only [σV, hu, hr]
  have hd : d j = s l u - g := by simp only [d, σV, hu, Pi.sub_apply, hr]
  refine ⟨substitution A t j l g r S s hrg, joint_uniform A m α t j l s,
    (axis_card (F := A.F) j).trans (A.hF hq), axis_add_mask S j hj, hd, ?_, ?_⟩
  · intro hg
    have hz : d j = 0 := hd.trans (sub_eq_zero.mpr hg.symm)
    refine ⟨hz, axis_annihilated j d hz, ?_⟩
    intro G
    exact exp_correct k A.σ A.ι A.hσ m (A.ν α) (A.hνσ α) G t j u ht l g S s hg
  · intro hg
    have hn : d j ≠ 0 := by rw [hd]; exact sub_ne_zero.mpr (Ne.symm hg)
    refine ⟨hn, axis_bijective j d hn, axis_uniform j d hn, ?_⟩
    intro G
    exact exp_incorrect k A.σ A.ι A.hσ m (A.ν α) (A.hνσ α) G t j u ht l g S hj s hg

/-- Conductor four has two slots and five splits completely.
Both classes of outcomes occur for the zero secret with lifts zero and one. -/
theorem lemma8_residue_nonvacuous :
    let X := (U11L8.slotTN 1 4 5).toAlg
    Nat.Prime 5 ∧ Nat.ModEq 4 5 1 ∧ Fintype.card X.U = 2 ∧ Fintype.card X.F = 5 ∧
    Residue X 1 1 1 ∧
    ∃ (s : Fin 1 → X.U → X.F) (l : Fin 1) (u j : X.U) (S : Finset X.U)
      (r₀ r₁ : X.U → X.F), j ∉ S ∧ r₀ u = s l u ∧ r₁ u ≠ s l u := by
  let X := (U11L8.slotTN 1 4 5).toAlg
  have hp : Nat.Prime 5 := by decide
  refine ⟨hp, by decide, ?_, X.hF hp, lemma8_residue X (by decide) hp 1 1 1, ?_⟩
  · change Fintype.card (U11L8.Uc 4) = 2
    rw [U11L8.card_Uc (by decide : 3 ≤ 4)]
    decide
  · exact ⟨0, 0, 1, 1, ∅, 0, 1, Finset.notMem_empty _, rfl, (one_ne_zero : (1 : X.F) ≠ 0)⟩

/-- If the rotated difference vanishes at j, the product is always
zero. The event that its j coordinate equals one has zero mass. -/
theorem lemma8_residue_fails {U F : Type} [DecidableEq U] [Field F] [Fintype F]
    [DecidableEq F] (j : U) (d : U → F) (hd : d j = 0) :
    (∀ v ∈ axis F j, v * d = 0) ∧
    ¬ Set.BijOn (fun v => v * d) (axis F j) (axis F j) ∧ ¬ UniformProduct j d := by
  have hz := axis_annihilated j d hd
  refine ⟨hz, ?_, ?_⟩
  · intro h
    have hm : (Pi.single j (1 : F) : U → F) ∈ axis F j := ⟨1, rfl⟩
    obtain ⟨v, hv, he⟩ := h.surjOn hm
    have he' : (0 : U → F) = Pi.single j (1 : F) := (hz v hv).symm.trans he
    simpa using congrFun he' j
  · intro h
    have he := h (fun x => if x j = 1 then 1 else 0)
    simp [hd] at he

end U11R
