import CombUnipotent.LeviExtension.LiftProjection

/-! # One set of homogeneous lifts works for every compact projection -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Columns Punctured
namespace CompactLift

variable {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  {A : Submodule Plane Y} {F : ℕ → End ℂ Y} {D : Q.g → End Plane Y}
  {e : Y →ₗ[ℂ] X} {T : Finset Y}

/-- The two inclusions of an enlarged lattice, in the same compact block. -/
def Both {ι : Type} (π : Y →ₗ[Plane] (ι → Plane)) (B : Submodule Plane Y) : Prop :=
  Function.Bijective (away Columns.s (inclusion t (B.map π))) ∧
  Function.Bijective (away t (inclusion Columns.s (B.map π)))

theorem block_axes (ha : Graded F A) (hl : Graded F (enlarge A D T))
    (he : ((enlarge A D T).restrictScalars ℂ).map e = ⊤)
    {ι : Type} [Fintype ι] (r : ι → ℕ) (π : Y →ₗ[Plane] (ι → Plane))
    (c : X →ₗ[ℂ] (ι → ℂ)) (hc : Function.Surjective c)
    (hπ : ∀ y i, MvPolynomial.eval ![1,0] (π y i) = c (e y) i)
    (hf : ∀ n y, π (F n y) = piece r n (π y))
    (hs : FullAt ![0,1] (A.map π)) :
    Both π (enlarge A D T) :=
  axes_of_points (block_graded π hf ha) (block_graded π hf hl)
    (Submodule.map_mono original_le) hs (full_block π c hc hπ he)

end CompactLift
end BMSZ.Theory.LeviExtension
