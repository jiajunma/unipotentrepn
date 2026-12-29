import CombUnipotent.LeviExtension.AxisPoint
import CombUnipotent.LeviExtension.LatticeFreeBlocks

/-! # The two punctured fibres from their values at the unit points -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Punctured
namespace Columns

variable {ι : Type} [Fintype ι] {r : ι → ℕ} {A L : Submodule Plane (ι → Plane)}

theorem axes_of_points (hg : GradedBlock r A) (hl : GradedBlock r L) (ha : A ≤ L)
    (hx : FullAt ![0,1] A) (hy : FullAt ![1,0] L) :
    Function.Bijective (away Columns.s (inclusion t L)) ∧
    Function.Bijective (away t (inclusion Columns.s L)) :=
  ⟨bijective_away (((point_iff symbol_coordinates hg).mp hx).enlarge ha).agree,
    bijective_away ((point_iff inducing_coordinates hl).mp hy).agree⟩

end Columns
end BMSZ.Theory.LeviExtension
