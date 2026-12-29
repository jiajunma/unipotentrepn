import CombUnipotent.Analysis.NativeDerivative
import CombUnipotent.Analysis.HeisenbergSmooth

/-! # Polynomial control of Heisenberg displacements and their derivatives -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg

open Heisenberg.Fourier Kernel OpenCell.Kernel
open Real
variable {l : ℕ}

/-- The last coordinate is fixed by the phase-space action. -/
def arguments (z : E l × E l) : Parameters l := (coordinates l).symm (displacement z)

theorem arguments_continuous : Continuous (arguments (l := l)) := by
  change Continuous (fun z : E l × E l ↦ ((displacement z).q, (displacement z).p, (displacement z).z))
  dsimp only [displacement, dot]
  fun_prop

theorem arguments_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E l × E l, ‖arguments z‖ ≤ M * wt z ^ 2 := by
  let q : E l × E l →L[ℝ] Coord l := -((√2)⁻¹ •
    (forget l).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (E l) (E l)))
  let p : E l × E l →L[ℝ] Coord l := (2*π/√2) •
    (forget l).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (E l) (E l))
  let a (z : E l × E l) : Parameters l := (q z, p z, 0)
  let b (z : E l × E l) : Parameters l := (0, 0, -dot (p z) (q z))
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b dot; fun_prop
  have e (t : ℝ) (z : E l × E l) : a (t • z) = t • a z := by simp [a]
  have g (t : ℝ) (z : E l × E l) : b (t • z) = t^2 • b z := by
    simp [b, smul_dot, dot_smul]
    ring
  obtain ⟨C,hC,h⟩ := quadratic_bound ha hb e g (normSeminorm ℝ _) continuous_norm
  have he (z : E l × E l) : arguments z = a z + b z := by
    change (q z,p z,-dot (p z) (q z)) = _
    simp [a,b]
  exact ⟨C,hC,fun z ↦ by rw [he]; exact h z⟩

theorem rho_polynomial (u : Model l) :
    Kernel.Polynomial fun a ↦ rho (coordinates l a) u := by
  refine ⟨orbit_continuous u, fun p hp ↦ ?_⟩
  obtain ⟨k, q, _, h⟩ := rho_moderate p hp
  exact ⟨k, q u, apply_nonneg _ _, fun a ↦ (h a u).trans_eq (mul_comm _ _)⟩

def tangentAction (u : Model l) : Parameters l →L[ℝ] Model l :=
  LinearMap.toContinuousLinearMap {
    toFun v := generator v.1 v.2.1 u + v.2.2 • (Complex.I • u)
    map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, generator_add, add_smul]; abel
    map_smul' r v := by simp [generator_smul, smul_add, mul_smul] }

def correction (u : Model l) (z : Parameters l × Parameters l) : Model l :=
  (dot z.1.2.1 z.2.1 - dot z.2.2.1 z.1.1) • (Complex.I • u)

def variation (u : Model l) : Parameters l × Parameters l → Model l :=
  (fun a : Parameters l × Model l ↦ rho (coordinates l a.1) a.2) ∘
    (fun z ↦ (z.1, tangentAction u z.2 + correction u z))

theorem variation_apply (u : Model l) (L : Model l →L[ℂ] ℂ) (a v : Parameters l) :
    L (variation u (a,v)) = differential u L a v := by
  change L (rho (coordinates l a) (generator v.1 v.2.1 u + v.2.2 • (Complex.I • u) +
    (dot a.2.1 v.1 - dot v.2.1 a.1) • (Complex.I • u))) = _
  simp only [differential_apply, central, ← Complex.coe_smul, map_add, map_smul, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

theorem correction_continuous (u : Model l) : Continuous (correction u) := by
  have h : Continuous fun z : Parameters l × Parameters l ↦
      dot z.1.2.1 z.2.1 - dot z.2.2.1 z.1.1 := by unfold dot; fun_prop
  exact h.smul (continuous_const (y := Complex.I • u))

theorem correction_smul (u : Model l) (t : ℝ) (z : Parameters l × Parameters l) :
    correction u (t • z) = t^2 • correction u z := by
  unfold correction
  rw [smul_smul]
  apply congrArg (fun r : ℝ ↦ r • (Complex.I • u))
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dot, dot_smul]
  ring

theorem tangent_bound (u : Model l) (q : Seminorm ℂ (Model l)) (hq : Continuous q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Parameters l × Parameters l,
      q (tangentAction u z.2 + correction u z) ≤ C * wt z ^ 2 := by
  let a (z : Parameters l × Parameters l) := tangentAction u z.2
  have h₁ : Continuous a := (tangentAction u).continuous.comp continuous_snd
  exact quadratic_bound h₁ (correction_continuous u) (fun r z ↦ map_smul (tangentAction u) r z.2)
    (correction_smul u) (q.restrictScalars ℝ) hq

theorem variation_polynomial (u : Model l) : Kernel.Polynomial (variation u) := by
  have hc : Continuous fun z : Parameters l × Parameters l ↦
      (z.1, tangentAction u z.2 + correction u z) :=
    continuous_fst.prodMk (((tangentAction u).continuous.comp continuous_snd).add (correction_continuous u))
  constructor
  · unfold variation
    exact (rho_joint (l := l)).comp hc
  intro p hp
  obtain ⟨k, q, hq, h⟩ := rho_moderate p hp
  obtain ⟨C, hC, hb⟩ := tangent_bound u q hq
  refine ⟨k+2, C, hC, fun z ↦ ?_⟩
  simp only [variation, Function.comp_apply]
  refine (h z.1 (tangentAction u z.2 + correction u z)).trans ?_
  have hz : wt z.1 ≤ wt z := add_le_add_right (norm_fst_le z) _
  rw [pow_add, mul_left_comm C]
  exact mul_le_mul (pow_le_pow_left₀ (wt_pos _).le hz k) (hb z)
    (apply_nonneg _ _) (pow_nonneg (wt_pos _).le _)

end BMSZ.Analysis.Heisenberg
