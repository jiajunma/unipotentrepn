import CombUnipotent.Analysis.PositivePeterRegular
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # The finite translation algebra separates points in every compact Hausdorff group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernels
open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.PeterWeyl QuotientDual
open scoped InnerProductSpace
variable {K : Type*} [Group K] {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]

theorem finite_coefficient (π : Action K P) {v : P} (hv : v ∈ finiteVectors π) (z : P) :
    FiniteKernel (coeff π z v) := by
  obtain ⟨S,hS,h⟩ := hv
  let T : S →ₗ[ℂ] K → ℂ := LinearMap.pi fun k ↦
    (innerSL ℂ z).toLinearMap.comp ((π k).toLinearEquiv.toLinearMap.comp S.subtype)
  apply of_finite (Submodule.FG.of_finite (N := T.range))
  intro a
  refine ⟨⟨π a v,h a⟩,?_⟩
  funext k
  change ⟪z,π k (π a v)⟫_ℂ = ⟪z,π (k*a) v⟫_ℂ
  rw [map_mul]
  rfl

theorem separates_compact (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] : (algebra (K := K)).SeparatesPoints := by
  obtain ⟨P,hp,hi,hs,π,hinj,hc⟩ := exists_faithful K
  intro x y hxy
  obtain ⟨v,hv,hne⟩ := separate π hc (show π x ≠ π y from fun h ↦ hxy (hinj h))
  let z := π x v - π y v
  have hf : Continuous (coeff π z v) := continuous_const.inner (hc v)
  refine ⟨coeff π z v,⟨⟨_,hf⟩,finite_coefficient π hv z,rfl⟩,?_⟩
  intro he
  apply hne
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right]
  exact sub_eq_zero.mpr he

theorem dense_compact (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] : Dense (algebra (K := K) : Set C(K,ℂ)) := by
  intro f
  change f ∈ (algebra (K := K)).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (separates_compact K)]
  trivial

end BMSZ.Analysis.OpenCell.Kernels
