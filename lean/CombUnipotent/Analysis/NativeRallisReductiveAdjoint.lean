import CombUnipotent.Analysis.NativeRallisReductiveDual
import CombUnipotent.Analysis.NativeRallisReductiveModel

/-! # Conjugation of trace-dual tensors -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} (M : Model G R c)

namespace Model

theorem trace_adjoint (g : G) (X Y : c.lie) :
    realTrace c.lie X (M.realAd g Y) = realTrace c.lie Y (M.realAd g⁻¹ X) := by
  rw [realTrace_symm c.lie Y]
  change (trace ℂ V (X.val * (M.realAd g Y).val)).re =
    (trace ℂ V ((M.realAd g⁻¹ X).val * Y.val)).re
  rw [realAd_apply,realAd_apply,inv_inv,trace_transfer]

theorem basis_transfer (g : G) {E : Type} [AddCommGroup E] [Module ℝ E]
    (F : c.lie →ₗ[ℝ] c.lie →ₗ[ℝ] E) :
    ∑ i, F (M.realAd g (c.a i)) (c.axisDual i) =
      ∑ i, F (c.a i) (M.realAd g⁻¹ (c.axisDual i)) :=
  trace_exchange c.a c.axisDual _ _ _ c.basis_forward c.basis_backward (M.trace_adjoint g) F

def realOrbit (X : c.lie) : Set c.lie := Set.range fun g ↦ M.realAd g X

variable [TopologicalSpace c.lie] [IsTopologicalAddGroup c.lie] [ContinuousSMul ℝ c.lie]
  [T2Space c.lie]

theorem closure_adjoint {X Y : c.lie} (h : Y ∈ closure (M.realOrbit X)) (g : G) :
    M.realAd g Y ∈ closure (M.realOrbit X) := by
  have hs : Set.MapsTo (M.realAd g) (M.realOrbit X) (M.realOrbit X) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨g*u,M.ad_mul g u X⟩
  exact hs.closure (M.realAd g).continuous_of_finiteDimensional h

theorem closure_nilpotent {X Y : c.lie} (hn : IsNilpotent X.val)
    (h : Y ∈ closure (M.realOrbit X)) : IsNilpotent Y.val := by
  obtain ⟨m,hx⟩ := hn
  let A := M.matrix.toLinearMap.comp c.lie.subtype
  have hc : IsClosed {Z : c.lie | (A Z) ^ m = 0} :=
    isClosed_eq (A.continuous_of_finiteDimensional.pow m) continuous_const
  have hs : M.realOrbit X ⊆ {Z : c.lie | (A Z) ^ m = 0} := by
    rintro _ ⟨g,rfl⟩
    change (M.matrix (M.realAd g X).val) ^ m = 0
    rw [← map_pow,M.ad_power_zero hx,map_zero]
  refine ⟨m,M.matrix.injective ?_⟩
  rw [map_pow,map_zero]
  exact closure_minimal hs hc h

end Model

end BMSZ.Analysis.OpenCell.Reductive
