import Mathlib
import MlweE
/-! Algebra of Lemma 8 ("one residue", step of the written proof), in a finite model.

Slots.  `U` is the finite commutative group of Galois automorphisms; it acts on the slots (the
primes above `q`) simply transitively, and `V = U → F` is `R^⋆/qR^⋆` in CRT coordinates, `F` the
residue field of size `q`.  `T` is the (finite) torus, `ι : V →+ T` the map `x ↦ x/q`, and
`σ t` the action of the automorphism `t` on `T`, compatible with `ι` and with the slot
permutation `x ↦ (u ↦ x (t⁻¹ u))`.

Proved here (finite sums): the identity of the construction of the circuit `W`: a transformed
input sample is, for the correct class, distributed as a sample of `H(S)`, and for every other
class as a sample of `H(S ∪ {j})`. -/
open Finset

namespace MlweH

section Alg
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k : ℕ}

/-- Slot permutation `σ_t` on `V = U → F`. -/
def σV (t : U) (x : U → F) : U → F := fun u => x (t⁻¹ * u)

/-- Inner product `⟨a, s⟩ = ∑ a_l s_l`. -/
def ip (a s : Fin k → U → F) : U → F := ∑ l, a l * s l

/-- Restriction to the slots in `S`. -/
def mask (S : Finset U) (y : U → F) : U → F := fun u => if u ∈ S then y u else 0

lemma σV_add (t : U) (x y : U → F) : σV t (x + y) = σV t x + σV t y := rfl
lemma σV_mul (t : U) (x y : U → F) : σV t (x * y) = σV t x * σV t y := rfl
lemma σV_sub (t : U) (x y : U → F) : σV t (x - y) = σV t x - σV t y := rfl

lemma σV_inj (t : U) : Function.Injective (σV (F := F) t) := by
  intro x y h
  funext u
  have := congrFun h (t * u)
  simpa [σV] using this

lemma ip_σ (t : U) (a s : Fin k → U → F) :
    ip (fun l => σV t (a l)) (fun l => σV t (s l)) = σV t (ip a s) := by
  funext u; simp [ip, σV, Finset.sum_apply]

lemma ip_add_left (a b s : Fin k → U → F) : ip (a + b) s = ip a s + ip b s := by
  funext u; simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right (a s s' : Fin k → U → F) : ip a (s + s') = ip a s + ip a s' := by
  funext u; simp [ip, mul_add, Finset.sum_add_distrib]

/-- The vector `e_l ⊗ (w at slot j)`. -/
def eVec (l : Fin k) (j : U) (w : F) : Fin k → U → F := Pi.single l (Pi.single j w)

lemma ip_eVec (l : Fin k) (j : U) (w : F) (s : Fin k → U → F) :
    ip (eVec l j w) s = Pi.single j w * s l := by
  funext u
  unfold ip eVec
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [Pi.single_eq_of_ne hl']
  · simp

/-- Transformed input sample of the circuit `W` (class `g`, slots `t`, `j`, coordinate `l`,
hybrid set `S`): `a' = σ_t a + v e_l`, `b' = σ_t b + (⟨a', s'⟩ + v g + y)/q`, with `v = w` at slot
`j`, `y = y0` restricted to `S`. -/
def transP (σ : U → T ≃+ T) (ι : (U → F) →+ T) (t j : U) (l : Fin k) (g : F) (S : Finset U)
    (s' a : Fin k → U → F) (b : T) (w : F) (y0 : U → F) : (Fin k → U → F) × T :=
  let a' : Fin k → U → F := (fun l' => σV t (a l')) + eVec l j w
  (a', σ t b + ι (ip a' s' + Pi.single j (w * g) + mask S y0))

/-- Sample of the hybrid `H(S)` with secret `sec`, noise `e`, and offset `y0` restricted to `S`. -/
def transV (ι : (U → F) →+ T) (S : Finset U) (sec a : Fin k → U → F) (e : T) (y0 : U → F) :
    (Fin k → U → F) × T :=
  (a, ι (ip a sec + mask S y0) + e)

variable (σ : U → T ≃+ T) (ι : (U → F) →+ T)
  (hσ : ∀ t x, σ t (ι x) = ι (σV t x))

include hσ in
/-- Master identity: the transformed sample equals a hybrid sample with secret `σ_t s + s'`,
noise `σ_t e` and a shifted offset. -/
lemma transP_eq (t j : U) (l : Fin k) (g : F) (S : Finset U) (s' s0 a : Fin k → U → F) (e : T)
    (w : F) (y0 : U → F) :
    transP σ ι t j l g S s' a (ι (ip a s0) + e) w y0 =
      ((fun l' => σV t (a l')) + eVec l j w,
        ι (ip ((fun l' => σV t (a l')) + eVec l j w) ((fun l' => σV t (s0 l')) + s') +
            (Pi.single j (w * g) - Pi.single j w * σV t (s0 l)) + mask S y0) + σ t e) := by
  unfold transP
  have h1 : ip (fun l' => σV t (a l')) (fun l' => σV t (s0 l')) = σV t (ip a s0) := ip_σ t a s0
  have h2 : ip ((fun l' => σV t (a l')) + eVec l j w) (fun l' => σV t (s0 l')) =
      σV t (ip a s0) + Pi.single j w * σV t (s0 l) := by
    rw [ip_add_left, h1, ip_eVec]
  rw [ip_add_right, h2]
  simp only [map_add, map_sub, hσ]
  abel


lemma bracket_eq (σ : U → T ≃+ T) (t j u : U) (ht : t * u = j) (l : Fin k) (g w : F)
    (s0 : Fin k → U → F) :
    (Pi.single j (w * g) - Pi.single j w * σV t (s0 l) : U → F) =
      Pi.single j (w * (g - s0 l u)) := by
  funext u'
  by_cases h : u' = j
  · subst h
    have : t⁻¹ * u' = u := by rw [← ht]; group
    simp [σV, this, mul_sub]
  · simp [Pi.single_eq_of_ne h]

lemma mask_insert_update (S : Finset U) (j : U) (hj : j ∉ S) (y0 : U → F) (z : F) :
    mask (insert j S) (Function.update y0 j z) = mask S y0 + Pi.single j z := by
  funext u
  by_cases h : u = j
  · subst h; simp [mask, hj]
  · simp [mask, h, Function.update_of_ne h, Pi.single_eq_of_ne h]

include hσ in
lemma transP_correct (t j u : U) (ht : t * u = j) (l : Fin k) (g : F) (S : Finset U)
    (s' s0 a : Fin k → U → F) (e : T) (w : F) (y0 : U → F) (hg : g = s0 l u) :
    transP σ ι t j l g S s' a (ι (ip a s0) + e) w y0 =
      transV ι S ((fun l' => σV t (s0 l')) + s') ((fun l' => σV t (a l')) + eVec l j w)
        (σ t e) y0 := by
  rw [transP_eq σ ι hσ, bracket_eq σ t j u ht, hg]
  simp [transV]

include hσ in
lemma transP_incorrect (t j u : U) (ht : t * u = j) (l : Fin k) (g : F) (S : Finset U)
    (hj : j ∉ S) (s' s0 a : Fin k → U → F) (e : T) (w : F) (y0 : U → F) :
    transP σ ι t j l g S s' a (ι (ip a s0) + e) w y0 =
      transV ι (insert j S) ((fun l' => σV t (s0 l')) + s')
        ((fun l' => σV t (a l')) + eVec l j w) (σ t e)
        (Function.update y0 j (w * (g - s0 l u))) := by
  rw [transP_eq σ ι hσ, bracket_eq σ t j u ht]
  simp only [transV, mask_insert_update S j hj]
  congr 2
  abel

/-! ### Weights and the finite probability space of one run -/

variable (k) in
/-- Randomness of one input sample: `((a, e), (w, y0))`. -/
abbrev QS (F U T : Type) (k : ℕ) := ((Fin k → U → F) × T) × (F × (U → F))

variable (k) in
/-- Randomness of one run of `D`: the secret `s'` and `m` samples. -/
abbrev QR (F U T : Type) (k m : ℕ) := (Fin k → U → F) × (Fin m → QS F U T k)

variable (ν : T → ℝ)

/-- Weight of one sample: uniform `a, w, y0` and noise `ν`. -/
noncomputable def wS (k : ℕ) (q : QS F U T k) : ℝ :=
  ((Fintype.card (Fin k → U → F) : ℝ) * Fintype.card F * Fintype.card (U → F))⁻¹ * ν q.1.2

/-- Weight of a run: uniform secret, independent samples. -/
noncomputable def wR (k m : ℕ) (q : QR F U T k m) : ℝ :=
  (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ∏ i, wS (F := F) (U := U) ν k (q.2 i)

/-- The instance seen by `D` in a hybrid run. -/
def instV (S : Finset U) (m : ℕ) (q : QR F U T k m) : Fin m → (Fin k → U → F) × T :=
  fun i => transV ι S q.1 (q.2 i).1.1 (q.2 i).1.2 (q.2 i).2.2

/-- The instance seen by `D` in a run on input samples of the secret `s0`. -/
def instP (S : Finset U) (t j : U) (l : Fin k) (g : F) (s0 : Fin k → U → F) (m : ℕ)
    (q : QR F U T k m) : Fin m → (Fin k → U → F) × T :=
  fun i => transP σ ι t j l g S q.1 (q.2 i).1.1 (ι (ip (q.2 i).1.1 s0) + (q.2 i).1.2)
    (q.2 i).2.1 (q.2 i).2.2


section Exp
variable (k) (m : ℕ)

/-- The change of variables of the correct class. -/
def phiC (σ : U → T ≃+ T) (t j : U) (l : Fin k) (s0 : Fin k → U → F) (q : QR F U T k m) :
    QR F U T k m :=
  ((fun l' => σV t (s0 l')) + q.1, fun i =>
    (((fun l' => σV t ((q.2 i).1.1 l')) + eVec l j (q.2 i).2.1, σ t (q.2 i).1.2), (q.2 i).2))

lemma phiC_inj (σ : U → T ≃+ T) (t j : U) (l : Fin k) (s0 : Fin k → U → F) :
    Function.Injective (phiC (F := F) k m σ t j l s0) := by
  intro q1 q2 h
  have h1 : q1.1 = q2.1 := by
    have := congrArg Prod.fst h
    simpa [phiC] using this
  have h2 : ∀ i, q1.2 i = q2.2 i := by
    intro i
    have := congrFun (congrArg Prod.snd h) i
    simp only [phiC, Prod.mk.injEq] at this
    obtain ⟨⟨ha, he⟩, hr⟩ := this
    have hw : (q1.2 i).2 = (q2.2 i).2 := hr
    have ha' : (fun l' => σV t ((q1.2 i).1.1 l')) = fun l' => σV t ((q2.2 i).1.1 l') := by
      rw [hw] at ha
      exact add_right_cancel ha
    have : (q1.2 i).1.1 = (q2.2 i).1.1 := by
      funext l'
      exact σV_inj t (congrFun ha' l')
    exact Prod.ext (Prod.ext this ((σ t).injective he)) hw
  exact Prod.ext h1 (funext h2)

lemma wR_phiC (ν : T → ℝ) (hν : ∀ t e, ν (σ t e) = ν e) (t j : U) (l : Fin k)
    (s0 : Fin k → U → F) (q : QR F U T k m) :
    wR ν k m (phiC k m σ t j l s0 q) = wR ν k m q := by
  unfold wR wS phiC
  simp [hν]


/-- The change of variables of a wrong class (`d = g - s0_l(u) ≠ 0`). -/
def phiI (σ : U → T ≃+ T) (t j : U) (l : Fin k) (d : F) (s0 : Fin k → U → F)
    (q : QR F U T k m) : QR F U T k m :=
  ((fun l' => σV t (s0 l')) + q.1, fun i =>
    (((fun l' => σV t ((q.2 i).1.1 l')) + eVec l j (q.2 i).2.1, σ t (q.2 i).1.2),
      ((q.2 i).2.2 j, Function.update (q.2 i).2.2 j ((q.2 i).2.1 * d))))

lemma phiI_inj (σ : U → T ≃+ T) (t j : U) (l : Fin k) (d : F) (hd : d ≠ 0)
    (s0 : Fin k → U → F) : Function.Injective (phiI (F := F) k m σ t j l d s0) := by
  intro q1 q2 h
  have h1 : q1.1 = q2.1 := by
    have := congrArg Prod.fst h
    simpa [phiI] using this
  have h2 : ∀ i, q1.2 i = q2.2 i := by
    intro i
    have := congrFun (congrArg Prod.snd h) i
    simp only [phiI, Prod.mk.injEq] at this
    obtain ⟨⟨ha, he⟩, hy, hu⟩ := this
    have hw : (q1.2 i).2.1 = (q2.2 i).2.1 := by
      have := congrFun hu j
      simp at this
      exact this.resolve_right hd
    have hy0 : (q1.2 i).2.2 = (q2.2 i).2.2 := by
      funext u
      by_cases hu' : u = j
      · subst hu'; exact hy
      · have := congrFun hu u
        simpa [Function.update_of_ne hu'] using this
    have ha' : (fun l' => σV t ((q1.2 i).1.1 l')) = fun l' => σV t ((q2.2 i).1.1 l') := by
      rw [hw] at ha
      exact add_right_cancel ha
    have : (q1.2 i).1.1 = (q2.2 i).1.1 := by
      funext l'
      exact σV_inj t (congrFun ha' l')
    exact Prod.ext (Prod.ext this ((σ t).injective he)) (Prod.ext hw hy0)
  exact Prod.ext h1 (funext h2)

lemma wR_phiI (ν : T → ℝ) (hν : ∀ t e, ν (σ t e) = ν e) (t j : U) (l : Fin k) (d : F)
    (s0 : Fin k → U → F) (q : QR F U T k m) :
    wR ν k m (phiI k m σ t j l d s0 q) = wR ν k m q := by
  unfold wR wS phiI
  simp [hν]

variable (ν : T → ℝ) (hν : ∀ t e, ν (σ t e) = ν e)
include hσ hν

/-- **One residue, correct class**: `D` sees a sample of `H(S)`. -/
theorem exp_correct (G : (Fin m → (Fin k → U → F) × T) → ℝ) (t j u : U) (ht : t * u = j)
    (l : Fin k) (g : F) (S : Finset U) (s0 : Fin k → U → F) (hg : g = s0 l u) :
    ∑ q : QR F U T k m, wR ν k m q * G (instP σ ι S t j l g s0 m q) =
      ∑ q : QR F U T k m, wR ν k m q * G (instV ι S m q) := by
  let E := Equiv.ofBijective _ ⟨phiC_inj k m σ t j l s0,
    Finite.injective_iff_surjective.1 (phiC_inj k m σ t j l s0)⟩
  rw [← Equiv.sum_comp E (fun q => wR ν k m q * G (instV ι S m q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : instP σ ι S t j l g s0 m q = instV ι S m (E q) := by
    funext i
    exact transP_correct σ ι hσ t j u ht l g S q.1 s0 _ _ _ _ hg
  rw [this]
  show _ = wR ν k m (phiC k m σ t j l s0 q) * _
  rw [wR_phiC (σ := σ) (k := k) (m := m) ν hν]

/-- **One residue, wrong class**: `D` sees a sample of `H(S ∪ {j})`. -/
theorem exp_incorrect (G : (Fin m → (Fin k → U → F) × T) → ℝ) (t j u : U) (ht : t * u = j)
    (l : Fin k) (g : F) (S : Finset U) (hj : j ∉ S) (s0 : Fin k → U → F) (hg : g ≠ s0 l u) :
    ∑ q : QR F U T k m, wR ν k m q * G (instP σ ι S t j l g s0 m q) =
      ∑ q : QR F U T k m, wR ν k m q * G (instV ι (insert j S) m q) := by
  have hd : g - s0 l u ≠ 0 := sub_ne_zero.2 hg
  let E := Equiv.ofBijective _ ⟨phiI_inj k m σ t j l _ hd s0,
    Finite.injective_iff_surjective.1 (phiI_inj k m σ t j l _ hd s0)⟩
  rw [← Equiv.sum_comp E (fun q => wR ν k m q * G (instV ι (insert j S) m q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : instP σ ι S t j l g s0 m q = instV ι (insert j S) m (E q) := by
    funext i
    exact transP_incorrect σ ι hσ t j u ht l g S hj q.1 s0 _ _ _ _
  rw [this]
  show _ = wR ν k m (phiI k m σ t j l (g - s0 l u) s0 q) * _
  rw [wR_phiI (σ := σ) (k := k) (m := m) ν hν]

end Exp
end Alg
end MlweH
