import Mathlib
import CycA
import U12A1_Defs
import U12A3_Hyp
import U12A3_Sub
import U12A3_Rank
import U12A3_Stable

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Semistability of rank-one module lattices, the stable minimiser, and the Gaussian mass bound

For a module lattice `M : CycA.ModLat L c k` (a Euclidean lattice `L` with an isometry `ζ`
satisfying `Φ_c(ζ) = 0`), with the fragments `CanonIso`, `CanonFirst`, `CanonExists`,
`PoissonLower` as explicit hypotheses:

* `chain_zeta_stable`: every term of a canonical chain is `ζ`-stable;
* `rank_dvd`: a sublattice with `ζ W ⊆ W` has rank divisible by `φ(c)`;
* `semistable_rank1`: for `k = 1` and `1 ≤ c`, `ndmin L = nd L ⊤`;
* `exists_stable_min`: a nonzero `ζ`-stable sublattice `W` with `nd L W = ndmin L` and `φ(c) ∣ rk W`;
* `lemma124`: `(nd L ⊤ / ndmin L)^φ(c) ≤ ρ_{nd L ⊤}(L)`.

The statement of `semistable_rank1` carries the extra hypothesis `1 ≤ c`: for `c = 0` the
rank is `0`, `ndmin` of the zero lattice is the empty infimum `0` while `nd` is `1`
(`U12A3_NonVac.semistable_rank1_false_c0`).

The invariance clause `CanonIsoAt` quantifies over all terms `C.X i`, `i : ℕ`, but a canonical
chain constrains only `C.X i` for `i ≤ C.s`; `U12A3_NonVac.not_canonIso` shows `CanonIso` is
refutable. The theorems with the literal hypotheses are therefore proved, but their
hypothesis cannot be satisfied. The theorems `*_le` use `CanonIsoLe` (invariance for `i ≤ C.s`), which holds
for `ℤ²` (`U12A3_NonVac.instance_holds_Z2std`) and are the ones with satisfiable hypotheses.
-/

open CycA

namespace U12A3
open U12A1

variable {L : EucLat} {c k : ℕ}

/-- Every term of a canonical chain is stable under `ζ`. -/
theorem chain_zeta_stable (hiso : CanonIso) (M : ModLat L c k) (C : Chain L)
    (hC : IsCanonChain L C) (i : ℕ) : (C.X i).map M.ζ = C.X i :=
  chain_zeta_stable_lit (hiso L) M C hC i

/-- A sublattice `W` with `ζ W ⊆ W` has rank divisible by `φ(c)`. -/
theorem rank_dvd (M : ModLat L c k) (W : Submodule ℤ L.Λ) (hW : W.map M.ζ ≤ W) :
    Nat.totient c ∣ rkL L W :=
  rank_dvd_core M W hW

/-- A module lattice of rank one and conductor `c ≥ 1` is semistable. -/
theorem semistable_rank1 (hiso : CanonIso) (hfirst : CanonFirst) (hex : CanonExists)
    (M : ModLat L c 1) (hc : 1 ≤ c) : ndmin L = nd L ⊤ :=
  semistable_rank1_at (hiso L).toLe (hfirst L) (hex L) M hc

/-- The first term of the canonical filtration is a stable minimiser. -/
theorem exists_stable_min (hiso : CanonIso) (hfirst : CanonFirst) (hex : CanonExists)
    (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ∃ W : Submodule ℤ L.Λ, W ≠ ⊥ ∧ W.map M.ζ = W ∧ nd L W = ndmin L ∧
      Nat.totient c ∣ rkL L W :=
  exists_stable_min_at (hiso L).toLe (hfirst L) (hex L) M hne

/-- Lower bound for the Gaussian mass of `L` at the parameter `nd L ⊤`. -/
theorem lemma124 (hP : PoissonLower) (hiso : CanonIso) (hfirst : CanonFirst)
    (hex : CanonExists) (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ENNReal.ofReal ((nd L ⊤ / ndmin L) ^ Nat.totient c) ≤ rho L (nd L ⊤) ⊤ := by
  obtain ⟨W, hW, -, hnd, hdvd⟩ := exists_stable_min hiso hfirst hex M hne
  exact lemma124_core W hW hnd (Nat.le_of_dvd (rkL_pos_of_ne_bot W hW) hdvd)
    (poissonLowerSub_of_at W (hP _))

/-! ### Corrected forms

`CanonIsoLe` requires the invariance only for the terms `i ≤ C.s`. The literal `CanonIso` is
refutable (see `U12A3_NonVac`, `not_canonIso`), so the following statements are the ones with
satisfiable hypotheses. -/

/-- The terms `C.X i` with `i ≤ C.s` of a canonical chain are stable under `ζ`. -/
theorem chain_zeta_stable_le (hiso : CanonIsoLe) (M : ModLat L c k) (C : Chain L)
    (hC : IsCanonChain L C) (i : ℕ) (hi : i ≤ C.s) : (C.X i).map M.ζ = C.X i :=
  chain_zeta_stable_at (hiso L) M C hC i hi

/-- Corrected `semistable_rank1`. -/
theorem semistable_rank1_le (hiso : CanonIsoLe) (hfirst : CanonFirst) (hex : CanonExists)
    (M : ModLat L c 1) (hc : 1 ≤ c) : ndmin L = nd L ⊤ :=
  semistable_rank1_at (hiso L) (hfirst L) (hex L) M hc

/-- Corrected `exists_stable_min`. -/
theorem exists_stable_min_le (hiso : CanonIsoLe) (hfirst : CanonFirst) (hex : CanonExists)
    (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ∃ W : Submodule ℤ L.Λ, W ≠ ⊥ ∧ W.map M.ζ = W ∧ nd L W = ndmin L ∧
      Nat.totient c ∣ rkL L W :=
  exists_stable_min_at (hiso L) (hfirst L) (hex L) M hne

/-- Corrected `lemma124`. -/
theorem lemma124_le (hP : PoissonLower) (hiso : CanonIsoLe) (hfirst : CanonFirst)
    (hex : CanonExists) (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ENNReal.ofReal ((nd L ⊤ / ndmin L) ^ Nat.totient c) ≤ rho L (nd L ⊤) ⊤ := by
  obtain ⟨W, hW, -, hnd, hdvd⟩ := exists_stable_min_le hiso hfirst hex M hne
  exact lemma124_core W hW hnd (Nat.le_of_dvd (rkL_pos_of_ne_bot W hW) hdvd)
    (poissonLowerSub_of_at W (hP _))

end U12A3
