import Mathlib
import U05C2_Final2

namespace U05C2
open Filter Topology

theorem Bnd.mulE {e1 e2 e : ℝ} {F G : ℕ → ℝ → ℝ} (hF : Bnd e1 F) (hG : Bnd e2 G) (h : e1 + e2 ≤ e) :
    Bnd e (fun n L => F n L * G n L) := (Bnd.mul hF hG).mono_exp h

theorem Bnd.addE {e1 e2 e : ℝ} {F G : ℕ → ℝ → ℝ} (hF : Bnd e1 F) (hG : Bnd e2 G) (h1 : e1 ≤ e) (h2 : e2 ≤ e) :
    Bnd e (fun n L => F n L + G n L) := Bnd.add (hF.mono_exp h1) (hG.mono_exp h2)

theorem Bnd.constE {e : ℝ} (c : ℝ) (hc : 0 ≤ c) (h : 0 ≤ e) : Bnd e (fun _ _ => c) :=
  (bnd_const c hc).mono_exp h

theorem Bnd.nat : Bnd 1 (fun n _ => (n : ℝ)) := by
  refine ⟨0, fun η hη => ⟨1, zero_le_one, fun n hn L hL => ⟨by positivity, ?_⟩⟩⟩
  have : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + η) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  simpa using this

theorem Bnd.logn : Bnd 0 (fun n _ => (Nat.log 2 n : ℝ) + 1) := by
  refine ((bnd_polylog 1).mono_exp le_rfl).of_le (fun n L => by positivity) (fun n L _ _ => ?_)
  simp only [pow_one]; linarith

section
variable {P : Prims} (U : UData P)

theorem Bnd.log2 : Bnd 0 (fun n _ => (Nat.log 2 n : ℝ) + 2) := by
  refine ((bnd_polylog 1)).of_le (fun n L => by positivity) (fun n L _ _ => ?_)
  simp

theorem callU_bnd {g : ℝ} (hg : 0 ≤ g) {c b N R : ℕ → ℝ} (hc : Bnd 0 (fun n _ => c n))
    (hb : Bnd g (fun n _ => b n)) (hN : Bnd g (fun n _ => N n)) (hR : Bnd g (fun n _ => R n)) :
    Bnd g (fun n L => callU U (c n) (b n) (N n) (R n) n L) := by
  unfold callU
  have k2 : Bnd 0 (fun (_ : ℕ) (_ : ℝ) => (2 : ℝ)) := bnd_const 2 (by norm_num)
  have k4 : Bnd 0 (fun (_ : ℕ) (_ : ℝ) => (4 : ℝ)) := bnd_const 4 (by norm_num)
  have t1 : Bnd 0 (fun n (_ : ℝ) => 2 * c n) := Bnd.mulE k2 hc (by norm_num)
  have e1 : Bnd g (fun n (_ : ℝ) => 2 * c n * b n) := Bnd.mulE t1 hb (by simp)
  have e2 : Bnd g (fun n (_ : ℝ) => 2 * c n * N n) := Bnd.mulE t1 hN (by simp)
  have e12 : Bnd g (fun n (_ : ℝ) => 2 * c n * b n + 2 * c n * N n) := Bnd.addE e1 e2 le_rfl le_rfl
  have e3 : Bnd g (fun n L => (2 * c n * b n + 2 * c n * N n) * U.Uar n L) :=
    Bnd.mulE e12 U.b_ar (by simp)
  have f1 : Bnd g (fun n (_ : ℝ) => b n + 1) := Bnd.addE hb (Bnd.constE 1 zero_le_one hg) le_rfl le_rfl
  have t2 : Bnd 0 (fun n L => 2 * c n * U.Ufr n L) := Bnd.mulE t1 U.b_fr (by simp)
  have e4 : Bnd g (fun n L => 2 * c n * U.Ufr n L * (b n + 1)) := Bnd.mulE t2 f1 (by simp)
  have t3 : Bnd g (fun n (_ : ℝ) => 4 * N n) := Bnd.mulE k4 hN (by simp)
  have f2 : Bnd g (fun n (_ : ℝ) => R n + 4 * N n + 4) :=
    Bnd.addE (Bnd.addE hR t3 le_rfl le_rfl) (Bnd.constE 4 (by norm_num) hg) le_rfl le_rfl
  have e5 : Bnd g (fun n L => (R n + 4 * N n + 4) * U.Uar n L) := Bnd.mulE f2 U.b_ar (by simp)
  have e6 : Bnd g (fun n L => 2 * U.Uar n L) := (Bnd.mulE k2 U.b_ar (by norm_num : (0:ℝ) + 0 ≤ 0)).mono_exp hg
  exact Bnd.addE (Bnd.addE (Bnd.addE e3 e4 le_rfl le_rfl) e5 le_rfl le_rfl) e6 le_rfl le_rfl

theorem leafU_bnd {g : ℝ} (hg : 0 ≤ g) {b : ℕ → ℝ} (hb : Bnd g (fun n _ => b n)) :
    Bnd g (fun n L => leafU U P (b n) n L) := by
  unfold leafU
  have hp := U.p2.1
  have kc : Bnd 0 (fun (_ : ℕ) (_ : ℝ) => 1 / P.pc2) := bnd_const _ (by positivity)
  have l2 : Bnd 0 (fun n (_ : ℝ) => (Nat.log 2 n : ℝ) + 2) := Bnd.log2
  have l2s : Bnd 0 (fun n (_ : ℝ) => ((Nat.log 2 n : ℝ) + 2) ^ 2) := bnd_polylog 2
  have a1 : Bnd g (fun n L => b n * U.Udd n L) := Bnd.mulE hb U.b_dd (by simp)
  have a2' : Bnd 0 (fun n L => U.Ufr n L * ((Nat.log 2 n : ℝ) + 2)) := Bnd.mulE U.b_fr l2 (by simp)
  have a2 : Bnd 0 (fun n L => U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L) :=
    Bnd.addE a2' U.b_ar le_rfl le_rfl
  have a3 : Bnd 0 (fun n L => ((Nat.log 2 n : ℝ) + 2) ^ 2 * (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L)) :=
    Bnd.mulE l2s a2 (by simp)
  have a13 : Bnd g (fun n L => b n * U.Udd n L + ((Nat.log 2 n : ℝ) + 2) ^ 2 *
      (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L)) := Bnd.addE a1 a3 le_rfl hg
  have a4 : Bnd g (fun n L => (1 / P.pc2) * (b n * U.Udd n L + ((Nat.log 2 n : ℝ) + 2) ^ 2 *
      (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L))) := Bnd.mulE kc a13 (by simp)
  have a5 : Bnd g (fun n L => b n * ((Nat.log 2 n : ℝ) + 1)) := Bnd.mulE hb Bnd.logn (by simp)
  exact Bnd.addE a4 a5 le_rfl le_rfl


end

section
variable {P : Prims} (U : UData P) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (γ : ℝ)

/-- The clipped bound for the whole run. -/
noncomputable def mainBoundC (c7 : ℕ) (n : ℕ) (L : ℝ) : ℝ :=
  n * U.Uq n L + prepC D γ n + NC D γ n * cC D γ n * bC D γ n * ((Nat.log 2 n : ℝ) + 1)
    + n * callU U (cC D γ n) (bC D γ n) (NC D γ n) (P.Rops (NN D γ n)) n L
    + (((Nat.log 2 (GC D γ n) : ℝ) + 2)) * (n * (callU U (cC D γ n) (bC D γ n) (NC D γ n) (P.Rops (NN D γ n)) n L
        + leafU U P (bC D γ n) n L))
    + ((c7 : ℝ) * ((Nat.log 2 n : ℝ) + 1)) * (n * (PolyFactor.ell n (tpar γ n)) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / tpar γ n) * (n * U.Uf n L))

/-- The bound for the whole run is `n ^ (1 + γ/(1+γ) + o(1)) poly(L)`. -/
theorem bnd_mainBoundC {γ : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαγ : α ≤ γ) (hβγ : β ≤ γ) (c7 : ℕ)
    (hrops : Bnd 1 (fun N (_ : ℝ) => P.Rops N)) :
    Bnd (1 + γ / (1 + γ)) (mainBoundC U D γ c7) := by
  set g := γ / (1 + γ) with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g ≤ 1 := by rw [hgdef, div_le_one (by linarith)]; linarith
  have fc : Bnd 0 (fun n (_ : ℝ) => cC D γ n) := (sb_c D γ hγ hα).toBnd
  have fb : Bnd g (fun n (_ : ℝ) => bC D γ n) := (sb_b D γ hγ hα hαγ).toBnd
  have fN : Bnd g (fun n (_ : ℝ) => NC D γ n) := (sb_N D γ hγ hβ hβγ).toBnd
  have fR : Bnd g (fun n (_ : ℝ) => P.Rops (NN D γ n)) := by
    have := Bnd.comp (N := NN D γ) hrops (sb_NN D γ hγ hβ hβγ) (fun n _ => one_le_NN D γ D.shape n)
      (by norm_num) hg0
    simpa using this
  have cu : Bnd g (fun n L => callU U (cC D γ n) (bC D γ n) (NC D γ n) (P.Rops (NN D γ n)) n L) :=
    callU_bnd U hg0 fc fb fN fR
  have lu : Bnd g (fun n L => leafU U P (bC D γ n) n L) := leafU_bnd U hg0 fb
  have hn1 : Bnd 1 (fun n (_ : ℝ) => (n : ℝ)) := Bnd.nat
  have T1 : Bnd (1 + g) (fun n L => (n : ℝ) * U.Uq n L) := Bnd.mulE hn1 U.b_q (by linarith)
  have T2 : Bnd (1 + g) (fun n (_ : ℝ) => prepC D γ n) := ((sb_prep D γ hγ).toBnd).mono_exp (by linarith)
  have T3 : Bnd (1 + g) (fun n (_ : ℝ) => NC D γ n * cC D γ n * bC D γ n * ((Nat.log 2 n : ℝ) + 1)) := by
    have a : Bnd g (fun n (_ : ℝ) => NC D γ n * cC D γ n) := Bnd.mulE fN fc (by simp)
    have b : Bnd (g + g) (fun n (_ : ℝ) => NC D γ n * cC D γ n * bC D γ n) := Bnd.mulE a fb le_rfl
    have c : Bnd (g + g) (fun n (_ : ℝ) => NC D γ n * cC D γ n * bC D γ n * ((Nat.log 2 n : ℝ) + 1)) :=
      Bnd.mulE b Bnd.logn (by simp)
    exact c.mono_exp (by linarith)
  have T4 : Bnd (1 + g) (fun n L => (n : ℝ) * callU U (cC D γ n) (bC D γ n) (NC D γ n) (P.Rops (NN D γ n)) n L) :=
    Bnd.mulE hn1 cu le_rfl
  have dS : Bnd 0 (fun n (_ : ℝ) => (Nat.log 2 (GC D γ n) : ℝ) + 2) := (sb_dep D γ hγ hβ hβγ).toBnd
  have T5 : Bnd (1 + g) (fun n L => ((Nat.log 2 (GC D γ n) : ℝ) + 2) * ((n : ℝ) * (callU U (cC D γ n) (bC D γ n)
      (NC D γ n) (P.Rops (NN D γ n)) n L + leafU U P (bC D γ n) n L))) :=
    Bnd.mulE dS (Bnd.mulE hn1 (Bnd.addE cu lu le_rfl le_rfl) le_rfl) (by simp)
  have ell : Bnd g (fun n (_ : ℝ) => (PolyFactor.ell n (tpar γ n) : ℝ)) := (sb_ell γ hγ).toBnd
  have ntb : Bnd g (fun n (_ : ℝ) => (n : ℝ) / tpar γ n) := (sb_nt γ hγ).toBnd
  have V : Bnd 0 (fun n L => U.Uo n L / P.pc1 + U.Us n L) := by
    have hV : (fun n (L : ℝ) => U.Uo n L / P.pc1 + U.Us n L) = (fun n L => U.Uo n L * (1 / P.pc1) + U.Us n L) := by
      funext n L; ring
    rw [hV]
    exact Bnd.addE (Bnd.mulE U.b_o (bnd_const _ (by have := U.p1.1; positivity)) (by simp)) U.b_s le_rfl le_rfl
  have W1 : Bnd (1 + g) (fun n L => (n : ℝ) * (PolyFactor.ell n (tpar γ n)) * (U.Uo n L / P.pc1 + U.Us n L)) :=
    Bnd.mulE (Bnd.mulE hn1 ell le_rfl) V (by simp)
  have W2a : Bnd 1 (fun n L => (n : ℝ) * U.Uf n L) := Bnd.mulE hn1 U.b_f (by simp)
  have W2 : Bnd (1 + g) (fun n L => ((n : ℝ) / tpar γ n) * (n * U.Uf n L)) :=
    Bnd.mulE ntb W2a (by linarith)
  have dL : Bnd 0 (fun n (_ : ℝ) => (c7 : ℝ) * ((Nat.log 2 n : ℝ) + 1)) :=
    Bnd.mulE (bnd_const (c7 : ℝ) (by positivity)) Bnd.logn (by simp)
  have T6 : Bnd (1 + g) (fun n L => ((c7 : ℝ) * ((Nat.log 2 n : ℝ) + 1)) * (n * (PolyFactor.ell n (tpar γ n)) *
      (U.Uo n L / P.pc1 + U.Us n L) + ((n : ℝ) / tpar γ n) * (n * U.Uf n L))) :=
    Bnd.mulE dL (Bnd.addE W1 W2 le_rfl le_rfl) (by simp)
  unfold mainBoundC
  exact Bnd.addE (Bnd.addE (Bnd.addE (Bnd.addE (Bnd.addE T1 T2 le_rfl le_rfl) T3 le_rfl le_rfl) T4 le_rfl le_rfl)
    T5 le_rfl le_rfl) T6 le_rfl le_rfl

end
end U05C2
