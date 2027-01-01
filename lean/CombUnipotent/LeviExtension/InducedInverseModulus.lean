import CombUnipotent.LeviExtension.InducedFrameModulus
import CombUnipotent.LeviExtension.InducedInverseActual
import CombUnipotent.LeviExtension.InducedDifferenceModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology Matrix

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The actual inverse in the adjoint determinant multiplier. -/
theorem section_jet_adjoint_frame_inverse (D : Decomposition Q dk) (p : ℝ → Q) (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (N : ι → Matrix κ κ ℂ) (hN : ∀ i j : ι, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (hF0 : F 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(adjointFrameCurve N F (fun t : ℝ => (F t)⁻¹) t).det|) : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 ((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) := by
  refine section_jet_adjoint_frame D p F (fun t => (F t)⁻¹) U B N hN hF0 ?_ hF
    (factor_actual_inverse_derivative F U hF0 hF) hb hD
  change (F 0)⁻¹ = 1
  rw [hF0, inv_one]

end BMSZ.Theory.LeviExtension
