import Mathlib

/-!
# DilateReduce for module lattices: the abstract run, definitions

Ambient data. `E` is a real inner product space, `T` the isometry `zeta` of a module lattice of conductor `c`
(a lattice `M` is a module lattice when `T M ⊆ M`), `n >= 2` the dimension of the ambient space, `d > 0` the
input number of the procedure and `eta` the smoothing parameter of `Z`; `s = eta d`.

A basis is an `ℕ`-indexed family `B` together with a rank `r`; the lattice is spanned over `ℤ` by
`B 0, ..., B (r-1)`; Gram-Schmidt norms are those of `InnerProductSpace.gramSchmidt`, so that the Gram-Schmidt
norms of the first `k` vectors do not depend on `r`.

The run is a state machine. A state records the rank `r` and basis `B` of the current lattice `M`, the product
`A` of the dilations applied so far, the number `J` of dilations, the number of calls of `Sub`, the status, a
flag `ok` ("every answer so far was correct with factor `gamma0`") and ghost data for the counting argument
(the lattice at the first call).

Lean: cost model with named primitive costs. The run model counts the calls of `Sub` (primitive cost 1) and
the dilations (cost 1); bit lengths are not modelled.
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm of the `i`-th Gram-Schmidt vector of the family `B`. -/
noncomputable def gsn (B : ℕ → E) (i : ℕ) : ℝ := ‖gramSchmidt ℝ B i‖

/-- The lattice with basis `B 0, ..., B (r-1)`. -/
def lat (B : ℕ → E) (r : ℕ) : Submodule ℤ E := span ℤ (B '' Set.Iio r)

/-- All Gram-Schmidt norms of the first `r` vectors are at most `X`. -/
def GSle (B : ℕ → E) (r : ℕ) (X : ℝ) : Prop := ∀ i < r, gsn B i ≤ X

/-- Siegel reduced: `‖b~_i‖ ≤ 2^{(j-i)/2} ‖b~_j‖` for `i ≤ j < r`. -/
def Siegel (B : ℕ → E) (r : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < r → gsn B i ≤ (Real.sqrt 2) ^ (j - i) * gsn B j

/-- The first `r` vectors are linearly independent over `ℝ`. -/
def IsBasis (B : ℕ → E) (r : ℕ) : Prop := LinearIndepOn ℝ B (Set.Iio r)

/-- The product of the Gram-Schmidt norms of the first `r` vectors. -/
noncomputable def detB (B : ℕ → E) (r : ℕ) : ℝ := ∏ i ∈ range r, gsn B i

/-- Rank of a lattice: the dimension of its real span. -/
noncomputable def rk (M : Submodule ℤ E) : ℕ := Module.finrank ℝ (span ℝ (M : Set E))

/-- `N` is a primitive sublattice of `M`: `N ⊆ M` and every vector of `M` in the real span of `N` is in `N`. -/
def Prim (N M : Submodule ℤ E) : Prop :=
  N ≤ M ∧ ∀ x ∈ M, x ∈ span ℝ (N : Set E) → x ∈ N

/-- The lattice has a basis in the above sense. -/
def HasBasis (X : Submodule ℤ E) : Prop := ∃ B r, IsBasis B r ∧ lat B r = X

/-- The image of a lattice under a real linear map. -/
def img (T : E →ₗ[ℝ] E) (Λ : Submodule ℤ E) : Submodule ℤ E := Λ.map (T.restrictScalars ℤ)

/-- The lattice is stable under the isometry `T` (a module lattice). -/
def TStable (T : E →ₗ[ℝ] E) (M : Submodule ℤ E) : Prop := ∀ x ∈ M, T x ∈ M

/-- `a` is nearly orthogonal to the subspace `W` of the `n`-dimensional space: `|<a,y>| ≤ ‖a‖‖y‖/(8n)`. -/
def NearOrth (n : ℕ) (a : E) (W : Submodule ℝ E) : Prop :=
  ∀ y ∈ W, |inner ℝ a y| ≤ 1 / (8 * (n : ℝ)) * (‖a‖ * ‖y‖)

/-- The dual lattice of `X`: vectors of the real span of `X` with integral inner products with `X`. -/
def IsDual (X : Submodule ℤ E) (w : E) : Prop :=
  w ∈ span ℝ (X : Set E) ∧ ∀ x ∈ X, ∃ z : ℤ, inner ℝ w x = (z : ℝ)

end Basic

/-- The notions of the theory of lattices that are used by the run and are not defined here: the determinant of
a lattice, the largest `s`-smooth sublattice `X(s)`, the property of being `s`-smooth and the smoothing minima
`s_i(X)`. -/
structure LatThy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  det : Submodule ℤ E → ℝ
  sm : ℝ → Submodule ℤ E → Submodule ℤ E
  Smooth : ℝ → Submodule ℤ E → Prop
  smin : Submodule ℤ E → ℕ → ℝ

section Hyp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fact 2.1(f), first sentence: `det X = prod_i ‖b~_i‖` for a basis of `X`. -/
def Fact21fDet (Th : LatThy E) : Prop :=
  ∀ (B : ℕ → E) (r : ℕ), IsBasis B r → Th.det (lat B r) = detB B r

/-- Fact 2.1(f), second sentence: an injective linear map multiplies Gram-Schmidt norms by at most its norm. -/
def Fact21fMap : Prop :=
  ∀ (B : ℕ → E) (r : ℕ) (T : E →ₗ[ℝ] E) (μ : ℝ), IsBasis B r → Function.Injective T → 0 ≤ μ →
    (∀ y, ‖T y‖ ≤ μ * ‖y‖) → ∀ i < r, gsn (fun j => T (B j)) i ≤ μ * gsn B i

/-- Fact 2.1(f) for determinants: for a lattice `Λ` with a basis and an injective linear map `T` of norm at most
`μ` on `span Λ`, `det (T Λ) ≤ μ^{rk Λ} det Λ`. -/
def Fact21fDetMap (Th : LatThy E) : Prop :=
  ∀ (Λ : Submodule ℤ E) (T : E →ₗ[ℝ] E) (μ : ℝ), HasBasis Λ → Function.Injective T → 0 ≤ μ →
    (∀ y ∈ span ℝ (Λ : Set E), ‖T y‖ ≤ μ * ‖y‖) → Th.det (img T Λ) ≤ μ ^ rk Λ * Th.det Λ

/-- Lemma 2.2: for a basis `B` of `X` with `‖B~‖ ≤ X0` and a primitive sublattice `X1` of `X`,
`det (X / X1) = det X / det X1 ≤ ‖B~‖^{rk X - rk X1}`. -/
def Lemma22 (Th : LatThy E) : Prop :=
  ∀ (B : ℕ → E) (r : ℕ) (X1 : Submodule ℤ E) (X0 : ℝ), IsBasis B r → HasBasis X1 → Prim X1 (lat B r) →
    0 ≤ X0 → GSle B r X0 → Th.det (lat B r) ≤ Th.det X1 * X0 ^ (r - rk X1)

/-- Proposition 3.3 (first sentence, with monotonicity and (e)): `X(s)` is an `s`-smooth primitive sublattice of
`X` that contains every `s`-smooth sublattice of `X`; `X(s) ⊆ X(s')` for `s ≤ s'`; and if `X'` is a sublattice of
`X` that contains `X(s)`, then `X'(s') = X(s')` for all `s' ≤ s`. Lattices with a basis have a largest smooth
sublattice with a basis. -/
def Prop33 (Th : LatThy E) : Prop :=
  ∀ (X : Submodule ℤ E), HasBasis X → ∀ s : ℝ, 0 < s →
    HasBasis (Th.sm s X) ∧ Th.Smooth s (Th.sm s X) ∧ Prim (Th.sm s X) X ∧
    (∀ Y : Submodule ℤ E, Y ≤ X → Th.Smooth s Y → Y ≤ Th.sm s X) ∧
    (∀ s' : ℝ, s ≤ s' → Th.sm s X ≤ Th.sm s' X) ∧
    (∀ X' : Submodule ℤ E, X' ≤ X → Th.sm s X ≤ X' → ∀ s' : ℝ, 0 < s' → s' ≤ s → Th.sm s' X' = Th.sm s' X)

/-- Proposition 3.3(c): `w` in the dual lattice of `X` with `‖w‖ < eta / s` is orthogonal to `X(s)`. -/
def Prop33c (Th : LatThy E) (η : ℝ) : Prop :=
  ∀ (X : Submodule ℤ E), HasBasis X → ∀ s : ℝ, 0 < s → ∀ w : E, IsDual X w → ‖w‖ < η / s →
    ∀ x ∈ Th.sm s X, inner ℝ w x = (0 : ℝ)

/-- Lemma 3.2 (Linear images): if `Λ` is `s`-smooth, `T` is linear with `‖T‖ ≤ μ` on `span Λ` and
`T Λ ⊆ Λ' ⊆ span T Λ`, then `Λ'` is `μ s`-smooth. -/
def LinearImages (Th : LatThy E) : Prop :=
  ∀ (Λ Λ' : Submodule ℤ E) (T : E →ₗ[ℝ] E) (s μ : ℝ), 0 < s → 0 < μ → Th.Smooth s Λ →
    (∀ y ∈ span ℝ (Λ : Set E), ‖T y‖ ≤ μ * ‖y‖) → img T Λ ≤ Λ' → (Λ' : Set E) ⊆ span ℝ (img T Λ : Set E) →
    Th.Smooth (μ * s) Λ'

/-- Lemma 3.7(b) with the definition of the smoothing minima: for a lattice `X` of rank `k` and `s > 0`, with
`r = rk X(s)`, `s_i(X) > s` for `r < i ≤ k` and `det (X / X(s)) ≥ prod_{i>r} s_i(X) / (eta sqrt k)`, that is
`det X ≥ det X(s) prod_{r < i ≤ k} s_i(X) / (eta sqrt k)`. -/
def Lemma37b (Th : LatThy E) (η : ℝ) : Prop :=
  ∀ (X : Submodule ℤ E), HasBasis X → ∀ s : ℝ, 0 < s →
    (∀ i, rk (Th.sm s X) < i → i ≤ rk X → s < Th.smin X i) ∧
    Th.det (Th.sm s X) * ∏ i ∈ Finset.Ioc (rk (Th.sm s X)) (rk X),
      (Th.smin X i / (η * Real.sqrt (rk X : ℝ))) ≤ Th.det X

/-- The data of the run: the dimension `n`, the numbers `d` and `eta`, the isometry `T`, the input lattice
`lat B0 r0` with a bound `G0` for its Gram-Schmidt norms, the factor `gamma0` of correct answers, the dilations
`Dil a'` (`E`-automorphisms) and the rounding map `rnd` that sends `a` to `a'`. -/
structure Par (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  d : ℝ
  η : ℝ
  γ0 : ℝ
  T : E →ₗ[ℝ] E
  B0 : ℕ → E
  r0 : ℕ
  G0 : ℝ
  Dil : E → (E ≃ₗ[ℝ] E)
  rnd : E → E

/-- `h = 2^{(n+1)/2}`. -/
noncomputable def hh (n : ℕ) : ℝ := (Real.sqrt 2) ^ (n + 1)

/-- The module dilations. For `a ≠ 0` and `D = Dil (rnd a)` (Lemma 23 and the numerical inputs): `D` commutes
with `T`; `‖y‖ ≤ ‖D y‖ ≤ 2‖y‖`; and for a module lattice `M` and `a` nearly orthogonal to the span of `M(2s)`,
`‖D y‖^2 ≤ (1 + 0.07/n^2) ‖y‖^2` on the span of `M(2s)` and `det (D M) ≥ 1.97 det M`. -/
def ModDil (P : Par E) (Th : LatThy E) : Prop :=
  ∀ a : E, a ≠ 0 →
    (∀ y, P.T (P.Dil (P.rnd a) y) = P.Dil (P.rnd a) (P.T y)) ∧
    (∀ y, ‖y‖ ≤ ‖P.Dil (P.rnd a) y‖ ∧ ‖P.Dil (P.rnd a) y‖ ≤ 2 * ‖y‖) ∧
    ∀ M : Submodule ℤ E, HasBasis M → TStable P.T M →
      NearOrth P.n a (span ℝ (Th.sm (2 * (P.η * P.d)) M : Set E)) →
      (∀ y ∈ span ℝ (Th.sm (2 * (P.η * P.d)) M : Set E),
        ‖P.Dil (P.rnd a) y‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) * ‖y‖ ^ 2) ∧
      1.97 * Th.det M ≤ Th.det (img (P.Dil (P.rnd a)).toLinearMap M)

/-- The counting inequality: `(2 h sqrt n)^n ≤ 1.97^{2 n^2}`, i.e. `n log (2 h sqrt n) ≤ 2 n^2 log 1.97`. -/
def CountIneq (n : ℕ) : Prop :=
  (2 * hh n * Real.sqrt n) ^ n ≤ (1.97 : ℝ) ^ (2 * n ^ 2)

/-- Answers of `Sub`. -/
inductive Ans (E : Type*) where
  | span (u : List E) : Ans E
  | orth (a : E) : Ans E

/-- Status of the run. -/
inductive Status (E : Type*) where
  | run : Status E
  | zero : Status E
  | out (u : List E) : Status E
  | fail : Status E

/-- A state of the run. -/
structure St (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  r : ℕ
  B : ℕ → E
  A : E ≃ₗ[ℝ] E
  J : ℕ
  calls : ℕ
  pre : Bool
  st : Status E
  ok : Prop
  fst : Bool
  r1 : ℕ
  L1 : Submodule ℤ E

/-- The initial state. -/
def init (P : Par E) : St E :=
  { r := P.r0, B := P.B0, A := LinearEquiv.refl ℝ E, J := 0, calls := 0, pre := true, st := Status.run,
    ok := True, fst := false, r1 := 0, L1 := ⊥ }

/-- A spanning answer is correct with factor `γ0` for the pair `(B, 2d)`: a finite list of vectors of `M` of norm
at most `γ0 (2 eta d)` that spans `span M`. -/
def SpanOK (P : Par E) (M : Submodule ℤ E) (u : List E) : Prop :=
  (∀ x ∈ u, x ∈ M ∧ ‖x‖ ≤ P.γ0 * (2 * (P.η * P.d))) ∧ span ℝ {x | x ∈ u} = span ℝ (M : Set E)

/-- A nearly orthogonal answer is correct for the pair `(B, 2d)`: a nonzero vector of `span M` nearly orthogonal
to `M(2s)`, `s = eta d`. -/
def OrthOK (P : Par E) (Th : LatThy E) (M : Submodule ℤ E) (a : E) : Prop :=
  a ≠ 0 ∧ a ∈ span ℝ (M : Set E) ∧ NearOrth P.n a (span ℝ (Th.sm (2 * (P.η * P.d)) M : Set E))

/-- The span of the vectors `T^j b_i`, `i < k`, `j ≥ 0`. -/
def modSpan (P : Par E) (B : ℕ → E) (k : ℕ) : Submodule ℝ E :=
  span ℝ {x | ∃ i < k, ∃ j : ℕ, x = (P.T ^ j) (B i)}

/-- Step 1 of the procedure (LLL reduction, removal of the last vectors while `‖b~_r‖ > 2d`, and, if vectors were
removed, replacement of `M` by `M^- ∩ S` with an LLL-reduced basis). -/
def Step1 (P : Par E) (S S' : St E) : Prop :=
  S.st = Status.run ∧ S.pre = true ∧
  ∃ Bl : ℕ → E, IsBasis Bl S.r ∧ lat Bl S.r = lat S.B S.r ∧ Siegel Bl S.r ∧
    (∀ X, GSle S.B S.r X → GSle Bl S.r X) ∧
    ∃ k ≤ S.r, (k = 0 ∨ gsn Bl (k - 1) ≤ 2 * P.d) ∧ (∀ i, k ≤ i → i < S.r → 2 * P.d < gsn Bl i) ∧
      ((k = S.r → S' = { S with B := Bl, pre := false, st := if S.r = 0 then Status.zero else Status.run }) ∧
       (k < S.r →
         ∃ (B' : ℕ → E) (r' : ℕ), IsBasis B' r' ∧
           lat B' r' = lat Bl S.r ⊓ (modSpan P Bl k).restrictScalars ℤ ∧ Siegel B' r' ∧
           (∀ X, GSle Bl k X → GSle B' r' X) ∧
           S' = { S with B := B', r := r', pre := false, st := if r' = 0 then Status.zero else Status.run }))

/-- Step 2: the call of `Sub` on `(B, 2d)`, with the answer `ans`. -/
def Call (P : Par E) (Th : LatThy E) (S : St E) (ans : Ans E) (S' : St E) : Prop :=
  S.st = Status.run ∧ S.pre = false ∧
  (let M := lat S.B S.r
   let F : Bool := true
   let r1' := if S.fst then S.r1 else S.r
   let L1' := if S.fst then S.L1 else M
   match ans with
   | Ans.span u => S' = { S with st := Status.out u, calls := S.calls + 1, ok := S.ok ∧ SpanOK P M u,
                                  fst := F, r1 := r1', L1 := L1' }
   | Ans.orth a =>
       (a ≠ 0 ∧ S.J < 3 * P.n ^ 2 ∧
         S' = { S with B := fun i => P.Dil (P.rnd a) (S.B i), A := S.A.trans (P.Dil (P.rnd a)), J := S.J + 1,
                       calls := S.calls + 1, pre := true, ok := S.ok ∧ OrthOK P Th M a,
                       fst := F, r1 := r1', L1 := L1' }) ∨
       ((a = 0 ∨ 3 * P.n ^ 2 ≤ S.J) ∧
         S' = { S with st := Status.fail, calls := S.calls + 1, ok := S.ok ∧ OrthOK P Th M a,
                       fst := F, r1 := r1', L1 := L1' }))

/-- Reachable states of the run. -/
inductive Reach (P : Par E) (Th : LatThy E) : St E → Prop
  | init : Reach P Th (init P)
  | step1 {S S' : St E} : Reach P Th S → Step1 P S S' → Reach P Th S'
  | call {S S' : St E} (ans : Ans E) : Reach P Th S → Call P Th S ans S' → Reach P Th S'

end Hyp

end U12Q2
