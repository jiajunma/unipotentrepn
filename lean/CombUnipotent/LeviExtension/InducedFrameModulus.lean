import CombUnipotent.LeviExtension.InducedFrameInitial
import CombUnipotent.LeviExtension.InducedFrameEntry
import CombUnipotent.LeviExtension.InducedFrameTangent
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

/-- The parabolic multiplier jet from the original matrix tangent. -/
theorem section_jet_adjoint_frame (D : Decomposition Q dk) (p : ℝ → Q) (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (N : ι → Matrix κ κ ℂ) (hN : ∀ i j : ι, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (hF0 : F 0 = 1) (hJ0 : J 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) ((-U) a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(adjointFrameCurve N F J t).det|) : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 ((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) := by
  rw [← adjointFrameTangent_original N U B hb]
  exact section_trace_jet D p (adjointFrameCurve N F J) (adjointFrameTangent N U)
    (adjointFrameCurve_at_zero F J hF0 hJ0 N hN)
    (adjointFrameCurve_derivative F J U hF0 hJ0 hF hJ N) hD

end BMSZ.Theory.LeviExtension
