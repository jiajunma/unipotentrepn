import CombUnipotent.Unitary.UFOrbitImage
import CombUnipotent.Unitary.UFOrbitFixed
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K E F X Y W V : Type} [Group K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- One group element acting on the Hilbert sum of the two real spaces. -/
def pairedOrbitAction (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (k : K) :
    WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F) :=
  LinearIsometryEquiv.withLpProdCongr 2 (R k) (S k)

/-- Read the scalar and vector tests in the ordinary product topology. -/
def pairedOrbitOutput (A : E →L[ℝ] X) (B : F →L[ℝ] Y) :
    WithLp 2 (E × F) →L[ℝ] (X × Y) :=
  (A.prodMap B).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

end BMSZ.Theory.Paper.JAMS
