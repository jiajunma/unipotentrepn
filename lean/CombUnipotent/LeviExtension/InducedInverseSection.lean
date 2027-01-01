import CombUnipotent.LeviExtension.InducedFrameSection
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

/-- The factored derivative with a single projected matrix curve. -/
theorem invertedValue_adjoint_frame_inverse (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u w : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (B : Matrix κ κ ℂ) (N : ι → Matrix κ κ ℂ) (hN : ∀ i j : ι, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (hF0 : F 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hb : (B - U)ᴴ = -(B - U)) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(adjointFrameCurve N F (fun t : ℝ => (F t)⁻¹) t).det|) (hw : sectionJet (fun t => X.act (S.levi (p t)) (invertedValue S k y)) (invertedValue S k y) w) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k z = u + (w + (((Matrix.trace (B * adjointTraceMatrix N)).re : ℂ) / 2) • invertedValue S k y) := by
  exact invertedValue_adjoint_frame S k y g p c hfactor z hy u w m h0 hu F
    (fun t => (F t)⁻¹) U B N hN hF0
    (by change (F 0)⁻¹ = 1; rw [hF0, inv_one]) hF
    (factor_actual_inverse_derivative F U hF0 hF) hb hD hw hc

end BMSZ.Theory.LeviExtension
