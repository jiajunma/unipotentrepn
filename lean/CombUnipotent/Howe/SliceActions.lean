import CombUnipotent.Howe.AlgebraicPaired

/-! # Simultaneous equivariance under compact-finite contraction -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable (M : HC s X) [FiniteDimensional ℂ V] (hs : ClassicalCover s)

theorem slice_compact (g : G) (v : X ⊗[ℂ] Y) (l : M.restricted) :
    M.slice ((M.K g).rTensor Y v) l =
      M.slice v ((M.restrictedDual hs).K g⁻¹ l) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [slice_pure,dual_compact]
  | add u v hu hv => simp [hu,hv]

theorem slice_lie (A : Q.g) (v : X ⊗[ℂ] Y) (l : M.restricted) :
    M.slice ((M.D A).rTensor Y v) l =
      -M.slice v ((M.restrictedDual hs).D A l) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [slice_pure,dual_lie]
  | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv,neg_add_rev,add_comm]

omit [FiniteDimensional ℂ V] in
theorem slice_left (F : End ℂ Y) (v : X ⊗[ℂ] Y) (l : M.restricted) :
    M.slice (F.lTensor X v) l = F (M.slice v l) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [slice_pure]
  | add u v hu hv => simp [hu,hv]

end BMSZ.AC.HC
