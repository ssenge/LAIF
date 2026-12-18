import Mathlib
import CycA
import U12L22_Main
import U12O_Ring
import U12O_Form

/-!
# The overlattice pairing

Let `c = 2^a` (`a >= 2`), `N = 2^(a-1)`, `O = Z[x]/(x^N + 1) = Rc (2^a)`, `O_q = O/qO`, and let
`M` be a module lattice of conductor `c` and rank `k` with `Z`-basis `b`. Let `q >= 2`, let
`g : Fin k -> L.Lambda` satisfy `IsCoprime (Dmat M b g).det (q : Z)`, and let
`aMap : Y/Lambda -> (q^(-1)O/O)^k` be the inverse of the `O`-linear bijection `Psi` of Lemma 22(b),
with `aMapQ : Y/Lambda -> O_q^k` its composition with `thetaR^(-1)`.

With the convention `formO M z w = sum_{j < N} BQ M z (zeta^j w) x^j` (`O`-linear in `z`,
conjugate-`O`-linear in `w`) and the dot product `dotRq u v = sum_i u_i * v_i` on `O_q^k`:
1. For `w in X*`, the map `z |-> formO M z w mod O` is well defined on `Y/Lambda` (zero on
   `Lambda`), `O`-linear, and takes values in `q^(-1)O/O`.
2. For each `w in X*`, there is a unique `s(w) in O_q^k` (namely `s(w)_i = formO M g_i w mod qO`)
   such that `formO M z w mod O = thetaR (dotRq (aMapQ [z]) (s(w)))` for all `z in Y`. Moreover,
   `w |-> s(w)` is additive.
3. The associated pair `(aMapQ [z], formO M z x + e mod Z^N)` in `O_q^k x (R/Z)^N` satisfies the
   modulo-lattice invariance and secret-shift identities (`pair_wellDefined`).
-/

open Polynomial Finset U12L22

namespace U12O

noncomputable section

variable {L : CycA.EucLat} {a k : ℕ}

/-! ### The coordinate isomorphisms `aMap` and `aMapQ` -/

/-- The `O`-linear isomorphism `Psi : (q^(-1)O/O)^k -> q^(-1)Lambda/Lambda` from Lemma 22(b). -/
def psiEquiv (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    (Fin k → QinvQuot (fR (2 ^ a)) q) ≃ₗ[Rc (2 ^ a)] QinvQuot (locQ M) q :=
  LinearEquiv.ofBijective (Psi M q (fun i => toR M (g i))) (lemma22b M b q g hg)

/-- The inverse `a : q^(-1)Lambda/Lambda -> (q^(-1)O/O)^k` of `Psi`. -/
def aMap (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    QinvQuot (locQ M) q ≃ₗ[Rc (2 ^ a)] (Fin k → QinvQuot (fR (2 ^ a)) q) :=
  (psiEquiv M b q g hg).symm

/-- The `O`-linear isomorphism `thetaR : O_q -> q^(-1)O/O`, `r mod qO |-> q^(-1) r mod O`. -/
def thetaREquiv (a q : ℕ) [NeZero q] :
    Rq (2 ^ a) q ≃ₗ[Rc (2 ^ a)] QinvQuot (fR (2 ^ a)) q :=
  LinearEquiv.ofBijective (thetaR (c := 2 ^ a) q (NeZero.ne q))
    (thetaR_bijective (c := 2 ^ a) q (NeZero.ne q))

/-- The `O`-linear isomorphism `aMapQ : q^(-1)Lambda/Lambda -> O_q^k`, obtained by identifying
`q^(-1)O/O` with `O_q` via `thetaR`. -/
def aMapQ (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    QinvQuot (locQ M) q ≃ₗ[Rc (2 ^ a)] (Fin k → Rq (2 ^ a) q) :=
  (aMap M b q g hg).trans (LinearEquiv.piCongrRight fun _ => (thetaREquiv a q).symm)

lemma thetaR_aMapQ (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ))
    (z : QinvQuot (locQ M) q) (i : Fin k) :
    thetaR (c := 2 ^ a) q (NeZero.ne q) (aMapQ M b q g hg z i) = aMap M b q g hg z i :=
  (thetaREquiv a q).apply_symm_apply (aMap M b q g hg z i)

lemma Psi_aMapQ (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ))
    (z : QinvQuot (locQ M) q) :
    Psi M q (fun i => toR M (g i))
      (fun i => thetaR (c := 2 ^ a) q (NeZero.ne q) (aMapQ M b q g hg z i)) = z := by
  have hfun : (fun i => thetaR (c := 2 ^ a) q (NeZero.ne q) (aMapQ M b q g hg z i)) =
      aMap M b q g hg z := funext (thetaR_aMapQ M b q g hg z)
  rw [hfun]
  exact (psiEquiv M b q g hg).apply_symm_apply z

/-! ### Part (1): `z |-> formO M z w mod O` on `Y / Lambda` -/

lemma formO_mem_qinvSub (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ)
    (z : qinvSub (locQ M) q) (w : dualLat ha M) :
    formO a M z.1 w.1 ∈ qinvSub (fR (2 ^ a)) q := by
  rw [mem_qinvSub]
  obtain ⟨x, hx⟩ := (mem_qinvSub (locQ M) q z.1).mp z.2
  refine ⟨formOInt ha M x w, ?_⟩
  rw [fR_formOInt, hx]
  change formO a M ((q : Rc (2 ^ a)) • z.1) w.1 = (q : Rc (2 ^ a)) • formO a M z.1 w.1
  rw [formO_smul_left ha, Algebra.linearMap_apply, Algebra.smul_def]

/-- The `O`-linear map `Y = q^(-1)Lambda -> q^(-1)O`, `z |-> formO M z w`, for `w in X*`. -/
def pairing0 (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (w : dualLat ha M) :
    qinvSub (locQ M) q →ₗ[Rc (2 ^ a)] qinvSub (fR (2 ^ a)) q where
  toFun z := ⟨formO a M z.1 w.1, formO_mem_qinvSub ha M q z w⟩
  map_add' z₁ z₂ := Subtype.ext (formO_add_left ha M z₁.1 z₂.1 w.1)
  map_smul' r z := Subtype.ext (by
    change formO a M (r • z.1) w.1 = r • formO a M z.1 w.1
    rw [formO_smul_left ha, Algebra.linearMap_apply, Algebra.smul_def])

lemma pairing0_coe (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (w : dualLat ha M)
    (z : qinvSub (locQ M) q) :
    ((pairing0 ha M q w z : qinvSub (fR (2 ^ a)) q) : RQ (2 ^ a)) = formO a M z.1 w.1 := rfl

/-- The `O`-linear pairing `Y/Lambda -> q^(-1)O/O`, `z mod Lambda |-> formO M z w mod O`,
for `w in X*`. -/
def pairingMod (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (w : dualLat ha M) :
    QinvQuot (locQ M) q →ₗ[Rc (2 ^ a)] QinvQuot (fR (2 ^ a)) q :=
  (fSub (locQ M) q).liftQ ((fSub (fR (2 ^ a)) q).mkQ ∘ₗ pairing0 ha M q w) (by
    intro z hz
    obtain ⟨x, hx⟩ : (z : VQ M) ∈ LinearMap.range (locQ M) := hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show formO a M z.1 w.1 ∈ LinearMap.range (fR (2 ^ a))
    rw [← hx]
    exact formO_mem_range_fR ha M x w.2)

lemma pairingMod_mk (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (w : dualLat ha M)
    (z : qinvSub (locQ M) q) :
    pairingMod ha M q w (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (pairing0 ha M q w z) := rfl

/-- Inclusion of `Lambda` into `Y = q^(-1)Lambda`. -/
def locQSub (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) : RMod M →ₗ[Rc (2 ^ a)] qinvSub (locQ M) q :=
  LinearMap.codRestrict (qinvSub (locQ M) q) (locQ M) (fun x => by
    rw [mem_qinvSub]
    exact ⟨(q : Rc (2 ^ a)) • x, map_smul (locQ M) (q : Rc (2 ^ a)) x⟩)

lemma locQSub_coe (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (x : RMod M) :
    ((locQSub M q x : qinvSub (locQ M) q) : VQ M) = locQ M x := rfl

lemma locQSub_mem_fSub (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (x : RMod M) :
    locQSub M q x ∈ fSub (locQ M) q :=
  ⟨x, rfl⟩

lemma pairingMod_locQSub (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (w : dualLat ha M)
    (x : RMod M) :
    pairingMod ha M q w (Submodule.Quotient.mk (locQSub M q x)) = 0 := by
  have h0 : (Submodule.Quotient.mk (locQSub M q x) : QinvQuot (locQ M) q) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (locQSub_mem_fSub M q x)
  rw [h0, map_zero]

/-! ### Part (2): The unique secret `s(w) in O_q^k` and its additivity -/

/-- The standard `O_q`-bilinear inner product on `O_q^k`: `dotRq u v = sum_i u_i * v_i`. -/
def dotRq {c q k : ℕ} (u v : Fin k → Rq c q) : Rq c q :=
  ∑ i : Fin k, u i * v i

/-- The secret `s(w) in O_q^k` associated with `w in X*` and generators `g`, defined by
`s(w)_i = formO M g_i w mod qO`. -/
def secretMap (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (g : Fin k → L.Λ)
    (w : dualLat ha M) : Fin k → Rq (2 ^ a) q :=
  fun i => Ideal.Quotient.mk (qIdeal (2 ^ a) q) (formOInt ha M (toR M (g i)) w)

lemma pairingMod_thetaM (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) [NeZero q]
    (w : dualLat ha M) (x : RMod M) :
    pairingMod ha M q w (thetaM M q (NeZero.ne q) (Submodule.Quotient.mk x)) =
      thetaR (c := 2 ^ a) q (NeZero.ne q)
        (Ideal.Quotient.mk (qIdeal (2 ^ a) q) (formOInt ha M x w)) := by
  change Submodule.Quotient.mk
      (pairing0 ha M q w (theta0 (locQ M) q (bij_VQ M q (NeZero.ne q)) x)) =
    Submodule.Quotient.mk
      (theta0 (fR (2 ^ a)) q (bij_RQ (c := 2 ^ a) q (NeZero.ne q)) (formOInt ha M x w))
  congr 1
  apply Subtype.ext
  show formO a M (divq q (bij_VQ M q (NeZero.ne q)) (locQ M x)) w.1 =
    divq q (bij_RQ (c := 2 ^ a) q (NeZero.ne q)) (fR (2 ^ a) (formOInt ha M x w))
  apply (bij_RQ (c := 2 ^ a) q (NeZero.ne q)).1
  show (q : Rc (2 ^ a)) • formO a M (divq q (bij_VQ M q (NeZero.ne q)) (locQ M x)) w.1 =
    (q : Rc (2 ^ a)) •
      divq q (bij_RQ (c := 2 ^ a) q (NeZero.ne q)) (fR (2 ^ a) (formOInt ha M x w))
  rw [smul_divq, fR_formOInt]
  have h1 : (q : Rc (2 ^ a)) • formO a M (divq q (bij_VQ M q (NeZero.ne q)) (locQ M x)) w.1 =
      formO a M ((q : Rc (2 ^ a)) • divq q (bij_VQ M q (NeZero.ne q)) (locQ M x)) w.1 := by
    rw [formO_smul_left ha, Algebra.linearMap_apply, Algebra.smul_def]
  rw [h1, smul_divq]

/-- The overlattice congruence: for every `w in X*` and every `z in Y/Lambda`,
`formO M z w mod O = thetaR (dotRq (aMapQ z) (secretMap w))`. -/
theorem pairingMod_eq_thetaR_dotRq (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ))
    (w : dualLat ha M) (z : QinvQuot (locQ M) q) :
    pairingMod ha M q w z =
      thetaR (c := 2 ^ a) q (NeZero.ne q)
        (dotRq (aMapQ M b q g hg z) (secretMap ha M q g w)) := by
  set u : Fin k → Rq (2 ^ a) q := aMapQ M b q g hg z
  have hz : z = Psi M q (fun i => toR M (g i))
      (fun i => thetaR (c := 2 ^ a) q (NeZero.ne q) (u i)) :=
    (Psi_aMapQ M b q g hg z).symm
  conv_lhs => rw [hz]
  rw [Psi_theta, Fintype.linearCombination_apply, map_sum, map_sum]
  unfold dotRq
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u i)
  have hsmul : u i • (Submodule.Quotient.mk (toR M (g i)) : MQ M q) =
      r • (Submodule.Quotient.mk (toR M (g i)) : MQ M q) := by
    have h1 : u i = r • (1 : Rq (2 ^ a) q) := by
      rw [← hr, Algebra.smul_def]
      simp
    rw [h1, smul_assoc, one_smul]
  rw [hsmul, map_smul, map_smul, pairingMod_thetaM, ← map_smul]
  congr 1
  change r • secretMap ha M q g w i = u i * secretMap ha M q g w i
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk (qIdeal (2 ^ a) q) r * secretMap ha M q g w i = _
  rw [hr]

/-- Uniqueness of the secret `s(w) in O_q^k`. -/
theorem secretMap_unique (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ))
    (w : dualLat ha M) (s' : Fin k → Rq (2 ^ a) q)
    (hs' : ∀ z : QinvQuot (locQ M) q,
      pairingMod ha M q w z =
        thetaR (c := 2 ^ a) q (NeZero.ne q) (dotRq (aMapQ M b q g hg z) s')) :
    s' = secretMap ha M q g w := by
  funext i
  let u : Fin k → Rq (2 ^ a) q := Pi.single i 1
  let z : QinvQuot (locQ M) q := (aMapQ M b q g hg).symm u
  have hz : aMapQ M b q g hg z = u := (aMapQ M b q g hg).apply_symm_apply u
  have h1 := pairingMod_eq_thetaR_dotRq ha M b q g hg w z
  have h2 := hs' z
  rw [hz] at h1 h2
  have hdot : dotRq u s' = dotRq u (secretMap ha M q g w) :=
    (thetaR_bijective (c := 2 ^ a) q (NeZero.ne q)).1 (h2.symm.trans h1)
  have hsingle : ∀ v : Fin k → Rq (2 ^ a) q, dotRq u v = v i := fun v => by
    unfold dotRq
    rw [Finset.sum_eq_single i]
    · simp only [u, Pi.single_eq_same, one_mul]
    · intro j _ hji
      simp only [u, Pi.single_eq_of_ne hji, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [hsingle, hsingle] at hdot

/-- Additivity of `w |-> s(w)` on `X*`. -/
theorem secretMap_add (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (g : Fin k → L.Λ)
    (w₁ w₂ : dualLat ha M) :
    secretMap ha M q g (w₁ + w₂) = secretMap ha M q g w₁ + secretMap ha M q g w₂ := by
  funext i
  simp only [secretMap, Pi.add_apply, formOInt_add_right, map_add]

theorem secretMap_zero (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (q : ℕ) (g : Fin k → L.Λ) :
    secretMap ha M q g 0 = 0 := by
  funext i
  simp only [secretMap, Pi.zero_apply, formOInt_zero_right, map_zero]

/-! ### Part (3): Associated pair `(a(z), formO M z x + e mod Z^N)` -/

/-- The real torus `(R/Z)^N`. -/
abbrev Torus (N : ℕ) := Fin N → (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))

/-- Reduction of `O_Q` modulo `O` into `(R/Z)^N` via the power-basis coordinates. -/
def toTorus (a : ℕ) (ha : 2 ≤ a) : RQ (2 ^ a) →+ Torus (2 ^ (a - 1)) where
  toFun u j := QuotientAddGroup.mk (coeffQ a ha u j : ℝ)
  map_zero' := by
    funext j
    simp [coeffQ_zero]
  map_add' u v := by
    funext j
    simp [coeffQ_add]

lemma toTorus_fR_eq_zero (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) :
    toTorus a ha (fR (2 ^ a) r) = 0 := by
  funext j
  change QuotientAddGroup.mk (coeffQ a ha (fR (2 ^ a) r) j : ℝ) = 0
  rw [coeffQ_fR, Rat.cast_intCast, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.intCast_mem_zmultiples_one _

/-- Descent of `toTorus` to `q^(-1)O / O -> (R/Z)^N`. -/
def toTorusQinv (a : ℕ) (ha : 2 ≤ a) (q : ℕ) :
    QinvQuot (fR (2 ^ a)) q →+ Torus (2 ^ (a - 1)) :=
  QuotientAddGroup.lift (fSub (fR (2 ^ a)) q).toAddSubgroup
    ((toTorus a ha).comp (qinvSub (fR (2 ^ a)) q).subtype.toAddMonoidHom) (by
      intro u hu
      obtain ⟨r, hr⟩ : (u : RQ (2 ^ a)) ∈ LinearMap.range (fR (2 ^ a)) := hu
      show toTorus a ha u.1 = 0
      rw [← hr]
      exact toTorus_fR_eq_zero a ha r)

lemma toTorusQinv_mk (a : ℕ) (ha : 2 ≤ a) (q : ℕ) (u : qinvSub (fR (2 ^ a)) q) :
    toTorusQinv a ha q (Submodule.Quotient.mk u) = toTorus a ha u.1 := rfl

/-- Projection `R^N -> (R/Z)^N`. -/
def toTorusVec (N : ℕ) : (Fin N → ℝ) →+ Torus N where
  toFun e j := QuotientAddGroup.mk (e j)
  map_zero' := by funext j; rfl
  map_add' _ _ := by funext j; rfl

lemma toTorusVec_intCast (N : ℕ) (m : Fin N → ℤ) :
    toTorusVec N (fun j => (m j : ℝ)) = 0 := by
  funext j
  change QuotientAddGroup.mk (m j : ℝ) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.intCast_mem_zmultiples_one (m j)

/-- The pair associated with `x in Lambda_Q`, `z in Y = q^(-1)Lambda`, and `e in R^N`:
`(aMapQ [z], formO M z x + e mod Z^N)` in `O_q^k x (R/Z)^N`. -/
def assocPair (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ))
    (x : VQ M) (z : qinvSub (locQ M) q) (e : Fin (2 ^ (a - 1)) → ℝ) :
    (Fin k → Rq (2 ^ a) q) × Torus (2 ^ (a - 1)) :=
  (aMapQ M b q g hg (Submodule.Quotient.mk z),
    toTorus a ha (formO a M z.1 x) + toTorusVec (2 ^ (a - 1)) e)

/-- Well-definedness of the associated pair modulo the lattice:
1. For `x in X*`, changing `z in Y` by a lattice vector `lam in Lambda` leaves `assocPair`
   unchanged (since `aMapQ` factors through `Y/Lambda` and `formO M lam x in O`).
2. For any `x in Lambda_Q` and `w in X*`, changing `x` by `w` adds `thetaR (dotRq (aMapQ [z]) (s w))`
   to the second component; in particular, changing `x` by `w in X*` preserves `assocPair` for
   `z in Lambda`, and changing `x` by `q • w in q X* = Y*` preserves `assocPair` for all `z in Y`.
3. Changing `e in R^N` by an integer vector in `Z^N` leaves `assocPair` unchanged. -/
theorem pair_wellDefined (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (g : Fin k → L.Λ) (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    (∀ (x : dualLat ha M) (z : qinvSub (locQ M) q) (lam : L.Λ) (e : Fin (2 ^ (a - 1)) → ℝ),
      assocPair ha M b q g hg x.1 (z + locQSub M q (toR M lam)) e =
        assocPair ha M b q g hg x.1 z e) ∧
    (∀ (x : VQ M) (w : dualLat ha M) (z : qinvSub (locQ M) q) (e : Fin (2 ^ (a - 1)) → ℝ),
      (assocPair ha M b q g hg (x + w.1) z e).1 = (assocPair ha M b q g hg x z e).1 ∧
      (assocPair ha M b q g hg (x + w.1) z e).2 =
        (assocPair ha M b q g hg x z e).2 +
          toTorusQinv a ha q (thetaR (c := 2 ^ a) q (NeZero.ne q)
            (dotRq (aMapQ M b q g hg (Submodule.Quotient.mk z)) (secretMap ha M q g w)))) ∧
    (∀ (x : VQ M) (w : dualLat ha M) (lam : L.Λ) (e : Fin (2 ^ (a - 1)) → ℝ),
      assocPair ha M b q g hg (x + w.1) (locQSub M q (toR M lam)) e =
        assocPair ha M b q g hg x (locQSub M q (toR M lam)) e) ∧
    (∀ (x : VQ M) (w : dualLat ha M) (z : qinvSub (locQ M) q) (e : Fin (2 ^ (a - 1)) → ℝ),
      assocPair ha M b q g hg (x + (q : Rc (2 ^ a)) • w.1) z e =
        assocPair ha M b q g hg x z e) ∧
    (∀ (x : VQ M) (z : qinvSub (locQ M) q) (e : Fin (2 ^ (a - 1)) → ℝ)
      (m : Fin (2 ^ (a - 1)) → ℤ),
      assocPair ha M b q g hg x z (e + fun j => (m j : ℝ)) =
        assocPair ha M b q g hg x z e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x z lam e
    unfold assocPair
    apply Prod.ext
    · have hmk : (Submodule.Quotient.mk (z + locQSub M q (toR M lam)) : QinvQuot (locQ M) q) =
          Submodule.Quotient.mk z := by
        rw [Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero _).mpr (locQSub_mem_fSub M q (toR M lam)), add_zero]
      rw [hmk]
    · have hform : formO a M (z + locQSub M q (toR M lam)).1 x.1 =
          formO a M z.1 x.1 + formO a M (locQ M (toR M lam)) x.1 :=
        formO_add_left ha M z.1 (locQ M (toR M lam)) x.1
      rw [hform, map_add, ← fR_formOInt ha M (toR M lam) x, toTorus_fR_eq_zero, add_zero]
  · intro x w z e
    refine ⟨rfl, ?_⟩
    show toTorus a ha (formO a M z.1 (x + w.1)) + toTorusVec (2 ^ (a - 1)) e =
      (toTorus a ha (formO a M z.1 x) + toTorusVec (2 ^ (a - 1)) e) +
        toTorusQinv a ha q (thetaR (c := 2 ^ a) q (NeZero.ne q)
          (dotRq (aMapQ M b q g hg (Submodule.Quotient.mk z)) (secretMap ha M q g w)))
    rw [← pairingMod_eq_thetaR_dotRq ha M b q g hg w (Submodule.Quotient.mk z),
      pairingMod_mk, toTorusQinv_mk, pairing0_coe, formO_add_right ha, map_add]
    abel
  · intro x w lam e
    unfold assocPair
    apply Prod.ext
    · rfl
    · rw [locQSub_coe, formO_add_right ha, map_add, ← fR_formOInt ha M (toR M lam) w,
        toTorus_fR_eq_zero, add_zero]
  · intro x w z e
    unfold assocPair
    apply Prod.ext
    · rfl
    · rw [formO_add_right ha, map_add]
      obtain ⟨y, hy⟩ := (mem_qinvSub (locQ M) q z.1).mp z.2
      have hq : formO a M z.1 ((q : Rc (2 ^ a)) • w.1) = formO a M (locQ M y) w.1 := by
        rw [formO_smul_right ha, map_natCast, ← formO_smul_left ha, ← hy]
      rw [hq, ← fR_formOInt ha M y w, toTorus_fR_eq_zero, add_zero]
  · intro x z e m
    unfold assocPair
    apply Prod.ext
    · rfl
    · rw [map_add, toTorusVec_intCast, add_zero]

end

end U12O
