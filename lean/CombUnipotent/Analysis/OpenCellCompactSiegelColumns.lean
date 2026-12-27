import CombUnipotent.Analysis.OpenCellCompactSiegelModular

/-! # Identify the two structures on the paired orthogonal columns -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
variable {l : E →ₗᵢ[ℝ] D} {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  {u : E →ₗ[ℝ] D}
variable (M : Hyperbolic.Space b)
    (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hd : Module.finrank ℝ D = 2 * Module.finrank ℝ E)
    (hl : ∀ x y, M.form (l x) (l y) = 0)
variable (ha : ∀ i x, l (a i x) = b i (l x))

def paired : Siegel.Datum I E where
  a i := (a i).toContinuousLinearMap
  tau := M.adj
  sign := M.sign
  transpose i := by
    obtain ⟨j,hj⟩ := M.transpose i
    refine ⟨j,ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x,a i y⟫_ℝ = ⟪a j x,y⟫_ℝ
    rw [← l.inner_map_map,← l.inner_map_map (a j x),ha,ha,hj]

include hR hl in
omit [FiniteDimensional ℝ D] in
theorem columns_form (x y : E × E) :
    M.form (columns M l x) (columns M l y) = (paired M ha).form x y := by
  rw [Hyperbolic.Space.form,columns_rotate M y hR,columns_inner M hR hl,
    real_inner_smul_left,add_comm]
  rfl

include hR in
omit [FiniteDimensional ℝ D] in
theorem columns_extra (i : I) (x : E × E) :
    columns M l ((paired M ha).extra i x) = b i (columns M l x) := by
  obtain ⟨j,hj⟩ := rotate M i
  have he : (paired M ha).dual i x.2 = a j x.2 := by
    apply ext_inner_right ℝ
    intro y
    rw [Siegel.Datum.dual,ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.2,a (M.adj i) y⟫_ℝ = _
    have z := M.adjoint_left i (M.R (l x.2)) (l y)
    rw [hj,← ha,← ha,Hyperbolic.Space.form,Hyperbolic.Space.form,hR,hR,
      l.inner_map_map,l.inner_map_map] at z
    rw [real_inner_comm,← z,real_inner_comm]
  rw [columns_apply,columns_apply,map_add,hj]
  change l (a i x.1) + M.R (l ((paired M ha).dual i x.2)) = _
  rw [he,ha,ha]

def basis : (E × E) ≃ₗ[ℝ] D := LinearEquiv.ofBijective _ (columns_bijective M hR hd hl)

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
