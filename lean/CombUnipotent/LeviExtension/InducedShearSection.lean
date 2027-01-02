import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedFrameSection
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

open scoped Matrix.Norms.Elementwise

open SmoothInduction
variable {J : Type} [Group J]

/-- The simultaneous frame formula supplies the modulus term at every factored section jet. -/
theorem levi_frame_section [TopologicalSpace H] (ρ : H →* (Matrix κ κ ℂ)) (P : Subgroup H) (K : Subgroup H) [MeasurableSpace K] (dk : Measure K) (D : Decomposition P dk) (N : ι → Matrix κ κ ℂ) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (hd : ∀ p : P, D.δ p = |(Matrix.of fun i j => realFrameEntry (N i) (ρ p.val * N j * ρ p.val⁻¹)).det|) (V : Action J) (W : Action H) (S : Sections D V W) (k₀ : K) (y : W.V) (g : ℝ → H) (p : ℝ → P) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k₀ : H)⁻¹ * g t = (p t : H) * (c t : H) * (k₀ : H)⁻¹) (z : W.V) (hy : sectionJet (fun t => W.act (g t) y) y z) (u w₁ : V.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k₀ * (c t)⁻¹) y) (invertedValue S k₀ y) u) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => ρ (p t).val⁻¹ a b) ((-U) a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hlevi : sectionJet (fun t => V.act (S.levi (p t)) (invertedValue S k₀ y)) (invertedValue S k₀ y) w₁) (hcont : ContinuousAt (fun z : ℝ × V.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k₀ z = u + (w₁ + (((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) / 2) • invertedValue S k₀ y) := by
  refine invertedValue_adjoint_frame S k₀ y g p c hfactor z hy u w₁ m h0 hu
    (fun t => ρ (p t).val) (fun t => ρ (p t).val⁻¹) U B N ho ?_ ?_ hF hJ hb ?_ hlevi hcont
  · simp only [h0, Subgroup.coe_one, inv_one, map_one]
  · simp only [h0, Subgroup.coe_one, inv_one, map_one]
  · exact Filter.Eventually.of_forall (fun t => hd (p t))

end BMSZ.Theory.LeviExtension
