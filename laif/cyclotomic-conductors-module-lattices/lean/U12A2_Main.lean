import U12A2_Index
import U12A2_Defs
import U12A2_Norms
import U12A2_Dual
import U12A2_NonVac

/-!
# Concrete cyclotomic module lattices: main collection

Collects the concrete lattice constructions and theorems over `𝓞 K` for a cyclotomic field
`K` of conductor `c`:

* `U12A2.detSq_index`: index formula `detSq L W = (relIndex W W' : ℝ)^2 * detSq L W'` for
  finite-index sublattices `W ≤ W'`.
* `U12A2.subLat`, `U12A2.idealSub`, `U12A2.idealLat`, `U12A2.omegaWt`, `U12A2.LamA`,
  `U12A2.zetaMod`: concrete Euclidean and module-lattice definitions over `𝓞 K`.
  Note on argument order: `LamA q A` binds the modulus `q : ℕ` before
  `A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)` because `q` appears in the type of `A`.
* `U12A2.nd_idealLat`: `nd (idealLat c K a ha) ⊤ = CycC.nu c * (Ideal.absNorm a : ℝ)^(1 / φ(c))`.
* `U12A2.detSq_powLat`: `detSq (subLat c K ⊤ (omegaWt d m ω2) _) ⊤ = ω2^(d φ(c)) * ν_c^(2(d+m)φ(c))`.
* `U12A2.index_LamA`: `(LamA q A).toAddSubgroup.index = q^(m φ(c))`.
* `U12A2.nd_LamA`: `nd (subLat c K (LamA q A) (omegaWt d m ω2) _) ⊤ = CycC.nu c * U12XT10.lamq (√ω2) q d m (d + m)` (for `0 < d + m`, `0 < q`, `0 < ω2`).
* `U12A2.dual_zeta`, `U12A2.idealLat_dual_rank_one`, `U12A2.detSq_dual_ideal`: module-lattice
  structure on `dualLat L` via `ζ' = (ζ⁻¹)^T` (for `2 ≤ c`) and its specialization to ideal lattices.
* Non-vacuity and failing cases at `c = 3` in `U12A2_NonVac`.
-/
