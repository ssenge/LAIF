# Proofs

Notation as in the [README](../README.md). |·| is the Euclidean norm or the spectral norm.

## Setting and conventions

The constraints are CM + Gx ≤ b with b > 0 componentwise; G = 0 for input constraints only. For a constant reference with an equilibrium (x̄, M̄, 0) that satisfies CM̄ + Gx̄ < b strictly, everything below holds for the deviations, with b replaced by b − CM̄ − Gx̄.

The dual equation is the projected one: λ_i' = v if λ_i > 0 or v > 0, and λ_i' = 0 otherwise, where v = k_i(CM + Gx − b)_i + e_i. The error is inside the projection, so λ ≥ 0 is preserved. For bounded measurable errors the right-hand side is a projection of a Lipschitz field, and solutions exist, are absolutely continuous and unique. If the error is written outside the projection, the statements hold for every solution that keeps λ ≥ 0.

Let σ = max S_i. Fix a matrix Y with n columns and set

    Ŷ = H^(1/2) Y,   A_Y = A + B̂Ŷ,   e = M − Yx,   ê = H^(1/2) e,   ξ = (x, ê).

For a positive definite P and s > 0 let

    Z = PB̂ − s(Ŷ+F̂)ᵀ − (s/k_p) A_Yᵀ Ŷᵀ,

    N = [ −(A_YᵀP + PA_Y)      −Z                               ]
        [ −Zᵀ                  2sI + (s/k_p)(ŶB̂ + B̂ᵀŶᵀ)      ],

    W = xᵀPx + (s/k_p)|ê|² + s Σ_i λ_i²/k_i.

For η in (0,1) let r = min_i ((1−η) b_i)² / |P^(−1/2)(G+CY)_iᵀ|², where (·)_i is the i-th row, and r = ∞ if G + CY = 0.

## Theorem 1

Let N ≥ νI with ν > 0, and |e_i| ≤ η k_i b_i/2 for all i. Put

    g² = |PB|² Δ_u² + (s/k_p)² (σΔ + |ŶB| Δ_u)²,    π = max(λ_max(P), s/k_p),
    ω  = 4π g²/ν² + 4g⁴/(ν² s η²) · max_i 1/(k_i b_i²).

If ω < r, every solution with W(0) < r stays in {W < r}. For every ω' > ω it reaches {W ≤ ω'} in finite time and stays there. Hence limsup |x|² ≤ ω/λ_min(P).

If all errors are zero and W(0) < r, then W(t) ≤ W(0) e^(−κt) with κ = min( ν/π, 2η min_i b_i √(k_i s/W(0)) ).

**Proof.** From H^(1/2)D = I,

    x'  = A_Y x + B̂ê + Be_u,
    ê'  = −k_p( ê + (Ŷ+F̂)x + DCᵀλ ) − Ŷ(A_Y x + B̂ê + Be_u) + diag(S)e_w.

Since êᵀDCᵀλ = eᵀCᵀλ, this gives

    d/dt [ xᵀPx + (s/k_p)|ê|² ] = −ξᵀNξ − 2s eᵀCᵀλ + 2xᵀPBe_u + (2s/k_p) êᵀ(diag(S)e_w − ŶBe_u),

and the last two terms are at most 2g|ξ| by the Cauchy-Schwarz inequality.

For the dual part, λ_iλ_i' = λ_i( k_i(CM+Gx−b)_i + e_i ) for almost all t: if λ_i > 0 the projection is inactive, and if λ_i = 0 both sides are zero. With CM = Ce + CYx,

    d/dt s Σ λ_i²/k_i = 2s λᵀCe − 2s λᵀ( b − (G+CY)x ) + 2s Σ λ_i e_i/k_i.

The term 2sλᵀCe cancels. If W < r then xᵀPx < r, so |((G+CY)x)_i| ≤ (1−η)b_i and b − (G+CY)x ≥ ηb. The last sum is at most sη bᵀλ. Together, on {W < r},

    W' ≤ −ν|ξ|² + 2g|ξ| − sη bᵀλ                                    (*)
       ≤ −[ ν|ξ|²/2 + sη bᵀλ − 2g²/ν ].

If the bracket is at most 0, then |ξ|² ≤ 4g²/ν² and bᵀλ ≤ 2g²/(νsη). Because Σ λ_i²/k_i ≤ (bᵀλ)² max_i 1/(k_i b_i²), it follows that W ≤ ω.

Take ω < ω' ≤ r₀ < r with W(0) ≤ r₀. If r = ∞, take r₀ = max(W(0), 2ω'), or any larger number if ω' = 0. On the compact set {ω' ≤ W ≤ r₀, λ ≥ 0} the bracket is continuous and positive, so it is at least some δ > 0, and W' ≤ −δ almost everywhere there. As W is absolutely continuous, it never exceeds r₀, it reaches ω' after time at most (r₀−ω')/δ, and it cannot leave {W ≤ ω'} afterwards. This also bounds the solution, so it exists for all times.

Without errors g = 0 and the dual term keeps its factor 2: W' ≤ −ν|ξ|² − 2sη bᵀλ. So W does not increase and λ_i ≤ √(k_i W(0)/s). Therefore sλ_i²/k_i ≤ sλ_i √(W(0)/(s k_i)), that is, 2sη b_iλ_i ≥ 2η b_i √(k_i s/W(0)) · sλ_i²/k_i. Together with ν|ξ|² ≥ (ν/π)(xᵀPx + (s/k_p)|ê|²) this gives W' ≤ −κW. ∎

At the equilibrium no constraint is active, so its multiplier λ = 0 is unique. The optimization problems met on the way may have multipliers that are not unique; the proof does not use them.

## Corollary A (results 1 and 2)

Let A_K be stable, Q₀ positive definite, and A_KᵀP + PA_K = −Q₀. Put

    p = |Q₀^(−1/2)PB̂|,   a = |F̂A_KQ₀^(−1/2)|,   b₁ = max(0, λ_max((F̂B̂ + B̂ᵀF̂ᵀ)/2)),

with p, a > 0. If k_p > b₁ + 2pa, then N > 0 for Y = −H⁻¹F and s = p k_p/a, and Theorem 1 applies on {W < r}. For M(0) = 0 and λ(0) = 0 the condition W(0) < r reads x₀ᵀ( P + (p/a)F̂ᵀF̂ )x₀ < r, which contains neither k_p nor k_d.

**Proof.** Here Ŷ = −F̂, A_Y = A_K and Z = PB̂ + (s/k_p)A_KᵀF̂ᵀ, so |Q₀^(−1/2)Z| ≤ p + sa/k_p = 2p. The lower block of N is at least 2s(1 − b₁/k_p)I = (2p/a)(k_p − b₁)I. By the Schur complement N > 0 if (2p/a)(k_p − b₁) > 4p². For the cold start ê = F̂x₀ and s/k_p = p/a. ∎

If a = 0 then F = 0, because A_K is invertible, and if p = 0 then BE = 0. In both cases the plant and the solver are not coupled in a loop.

## Corollary B (result 3)

Let G = 0, let A be stable, and let I + ½(Q(iω) + Q(iω)*) > 0 for all real ω, with Q(s) = F̂(sI−A)⁻¹B̂. Then for Y = 0 there are P and s with N > 0, N does not depend on k_p, and r = ∞. Without errors the closed loop is globally asymptotically stable for all k_p, k_d > 0. With errors that satisfy |e_i| ≤ ηk_ib_i/2 for some η in (0,1), the bound ω holds from every initial state.

**Proof.** For Y = 0 we have Z = PB̂ − sF̂ᵀ, and the lower block of N is 2sI. Divide by s and write P for P/s. The condition becomes

    [ −(AᵀP+PA)       −(PB̂−F̂ᵀ) ]
    [ −(PB̂−F̂ᵀ)ᵀ     2I          ]  > 0.

By the strict Kalman-Yakubovich-Popov lemma, which needs only that A has no eigenvalue on the imaginary axis, a symmetric solution P exists if and only if 2I + Q(iω) + Q(iω)* > 0 for all real ω and at infinity, where the value is 2I. The upper left block gives AᵀP + PA < 0, and P > 0 follows because A is stable. As G + CY = 0, r = ∞, and Theorem 1 applies. ∎

The decay rate κ depends on W(0), so the convergence is exponential on every bounded set of initial states.

**The condition on e_i.** Some bound of this type is needed. Let the constraints come in pairs ±, let e_w = e_u = 0 and e_i = 2k_ib_i, and start at zero. Then Cᵀλ = 0 by symmetry, x and M stay zero, and λ_i' = k_ib_i > 0, so λ grows without limit.

## The instability intervals (result 4)

Near the target no constraint is active, and in the equations for the input u = EM the state decouples from the other coordinates of M: u' = −k_p(u − Kx) with K = −EH⁻¹F.

*Spring-mass-damper.* Here x₁' = x₂, x₂' = −x₁ − 0.4x₂ + u and K = −(κ₁, κ₂) with κ₁ = 11.044, κ₂ = 4.721. The characteristic polynomial is

    z³ + (0.4+k_p)z² + (1 + 0.4k_p + k_pκ₂)z + k_p(1+κ₁).

By the Routh criterion the loop is unstable if and only if (0.4+κ₂)k_p² + (0.16 + 0.4κ₂ − κ₁)k_p + 0.4 ≤ 0 up to the two boundary points, that is, for 0.0457 < k_p < 1.711.

*Hover.* The loop splits into three axes q'' = u, u' = −k_p(u + g₁q + g₂q') with polynomial z³ + k_pz² + k_pg₂z + k_pg₁. An axis is unstable if and only if k_p < g₁/g₂. The largest ratio is 1.872, for roll and pitch.
