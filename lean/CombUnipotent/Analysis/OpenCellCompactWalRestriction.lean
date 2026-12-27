import CombUnipotent.Analysis.OpenCellCompactWalStable

/-! # Recovering the determinant of a stable plane by compression -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real RootDensity ClassicalSpace Polar Polar.Lie
open BMSZ.Analysis.Positive.ClassicalRoots
open scoped Classical Matrix Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

local notation "I" => Fin (Module.finrank ℂ V)

theorem sylvester {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    LinearMap.det (1 + g.comp f) = LinearMap.det (1 + f.comp g) := by
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix c,
    map_add,map_add,LinearMap.toMatrix_one,LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp b c b,LinearMap.toMatrix_comp c b c,Matrix.det_one_add_mul_comm]

theorem restriction {P : Module.End ℂ V} {S : Submodule ℂ V} (hP : LinearMap.IsProj S P)
    (L : Module.End ℂ V) (hL : ∀ x ∈ S, L x ∈ S) :
    LinearMap.det (1-P+L*P) = LinearMap.det (L.restrict hL) := by
  let f := P.codRestrict S hP.map_mem
  let g := (L-1).comp S.subtype
  have h₁ : 1-P+L*P = 1 + g.comp f := by
    apply LinearMap.ext
    intro x
    change x - P x + L (P x) = x + (L (P x) - P x)
    abel
  have h₂ : 1 + f.comp g = L.restrict hL := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val + P (L x.val - x.val) = L x.val
    rw [map_sub,hP.map_id _ (hL _ x.prop),hP.map_id _ x.prop,add_sub_cancel]
  rw [h₁,sylvester,h₂]

theorem block_det (g : G) (h : ∀ x ∈ plus H, op M g x ∈ plus H) :
    LinearMap.det ((op M g).restrict h) = compress (entries M H g) (selection (test H)) := by
  rw [← restriction (idemp H),← LinearMap.det_toMatrix H.D.b,
    map_add,map_sub,LinearMap.toMatrix_one,LinearMap.toMatrix_mul,to_matrix]
  rfl

end BMSZ.Analysis.OpenCell.Compact.Wallach
