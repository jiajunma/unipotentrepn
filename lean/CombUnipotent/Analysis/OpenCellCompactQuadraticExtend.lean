import CombUnipotent.Analysis.OpenCellCompactQuadraticAdapted

/-! # Surjectivity from real symplectic matrices to the classical model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
open BMSZ.Analysis.Symplectic
open scoped InnerProductSpace
variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Adapted C l) (hd : C.d = -1)

theorem complexify_action (g : C.realGroup) :
    complexify D (LinearMap.toContinuousLinearMap (D.act g)) = g.val.toLinearMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,y,rfl⟩ := D.decompose v
  simp only [map_add,map_smul,complexify_vec]
  change D.vec (D.act g x) + Complex.I • D.vec (D.act g y) = _
  rw [D.act_vec,D.act_vec]
  rfl

theorem complexify_real (L : Phase l →L[ℝ] Phase l) (v : V) :
    C.J (complexify D L v) = complexify D L (C.J v) := by
  obtain ⟨x,y,rfl⟩ := D.decompose v
  simp only [map_add,map_smul,map_smulₛₗ,complexify_vec,D.fixed]

include hd in
theorem complexify_form {L : Phase l →L[ℝ] Phase l} (hL : L ∈ matrices (phaseForm l))
    (v w : V) : C.B (complexify D L v) (complexify D L w) = C.B v w := by
  obtain ⟨x,y,rfl⟩ := D.decompose v
  obtain ⟨p,q,rfl⟩ := D.decompose w
  have h (x y : Phase l) : phaseForm l (L x) (L y) = phaseForm l x y := hL x y
  simp only [map_add,map_smul,complexify_vec,LinearMap.add_apply,
    LinearMap.smul_apply,phase_value D hd,h]

include hd in
theorem complexify_lift [FiniteDimensional ℂ V]
    {L : Phase l →L[ℝ] Phase l} (hL : L ∈ matrices (phaseForm l)) :
    ∃ g : C.realGroup, g.val.toLinearMap = complexify D L := by
  have hi : Function.Injective (complexify D L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply C.nondegenerate.1
    intro w
    rw [← complexify_form D hd hL v w,hv,map_zero,LinearMap.zero_apply]
  let g := LinearEquiv.ofBijective (complexify D L) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨⟨g,complexify_form D hd hL,complexify_real D L⟩,rfl⟩
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
