import CombUnipotent.Analysis.OpenCellClosureBound
import CombUnipotent.Analysis.OpenCellGeometryDense

/-! # Finite compact projections give matching Hilbert representatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
variable [PolynormableSpace ℂ A] [FirstCountableTopology A] [CompleteSpace A]

omit [IsUniformAddGroup D] [dk.IsOpenPosMeasure] in
theorem MetricPair.finite_match
    (m : MetricPair i σ B j v) (b : QuotientDual.Paired π σ B)
    (ha : Admissible dk i π)
    (hA : ∀ a, Continuous fun k ↦ σ (i k) a)
    (hI : ∀ a, Continuous fun k ↦ σ (i k)⁻¹ a)
    {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) (a : A) :
    ∃ d a', v d = j a' ∧ ∀ L : A →L[ℂ] ℂ,
      L a' = ∫ k, star (κ k) * L (σ (i k)⁻¹ a) ∂dk := by
  obtain ⟨S,hS,hs⟩ := ha κ hk hf
  obtain ⟨w,hw⟩ := accepts_compact (dk := dk) (i := fun k ↦ (i k)⁻¹)
    hI (fun k ↦ star (κ k)) hk.star a
  let M : Subspace ℂ (Module.Dual ℂ A) := S.map B
  have : FiniteDimensional ℂ M := by unfold M; infer_instance
  let f : A →L[ℂ] ℂ := (innerSL ℂ (j w)).comp j
  suffices hm : f.toLinearMap ∈ M by
    obtain ⟨d,_,hd⟩ := hm
    exact ⟨d,w,(m.match_iff _ _).mpr (fun x ↦ LinearMap.congr_fun hd x),hw⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M)]
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro y hy
  obtain ⟨z,hz⟩ := accepts_compact (dk := dk) (i := i) hA κ hk y
  have he : z = 0 := by
    apply b.right
    intro d
    obtain ⟨d',hd,hd'⟩ := hs d
    let L : A →L[ℂ] ℂ := ⟨B d,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let N : D →L[ℂ] ℂ := ⟨B.flip y,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
    change L z = 0
    rw [hz]
    change (∫ k, κ k * B d (σ (i k) y) ∂dk) = 0
    simp_rw [b.adjoint]
    exact (hd' N).symm.trans ((Submodule.mem_dualCoannihilator _).mp hy _ ⟨d',hd,rfl⟩)
  let g : A →L[ℂ] ℂ := (innerSL ℂ (j y)).comp j
  let l : A →L[ℂ] ℂ := (innerSL ℂ (j a)).comp j
  change ⟪j w,j y⟫_ℂ = 0
  calc
    _ = starRingEnd ℂ (g w) := (inner_conj_symm _ _).symm
    _ = l z := by
      rw [hw,hz,← integral_conj]
      apply integral_congr_ae
      refine Eventually.of_forall fun k ↦ ?_
      change starRingEnd ℂ (star (κ k) * ⟪j y,j (σ (i k)⁻¹ a)⟫_ℂ) =
        κ k * ⟪j a,j (σ (i k) y)⟫_ℂ
      rw [map_mul,← m.compact,inner_conj_symm]; simp
    _ = 0 := by rw [he,map_zero]

end Closure
end BMSZ.Analysis.OpenCell
