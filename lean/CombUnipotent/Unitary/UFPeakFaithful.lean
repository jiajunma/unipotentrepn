import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An element fixing a basis is the identity for a faithful action. -/
theorem unitaryPeak_basis_fixed [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (hD : Function.Injective D) (b : OrthonormalBasis ι ℂ V) (k : K) (h : ∀ i, D k (b i) = b i) : k = 1 := by
  apply hD
  have hlin :
      (D k).toLinearEquiv.toLinearMap = (D 1).toLinearEquiv.toLinearMap := by
    apply b.toBasis.ext
    intro i
    change D k (b i) = D 1 (b i)
    rw [h i, map_one]
    rfl
  apply LinearIsometryEquiv.ext
  intro x
  exact LinearMap.congr_fun hlin x

end BMSZ.Theory.Paper.JAMS
