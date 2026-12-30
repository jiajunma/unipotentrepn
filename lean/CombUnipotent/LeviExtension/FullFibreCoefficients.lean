import CombUnipotent.LeviExtension.FullFibreEvaluation
import CombUnipotent.LeviExtension.InducingCoefficients

/-! # The scaled operators on the Laurent expansion in the full fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

variable {F : ℕ → End ℂ Y}

theorem full_shift (hp : Raises F (fun y ↦ t • y)) (y : Y) (i : ℤ) :
    inducingCoefficients F E.fullValue (t • y) i =
      inducingCoefficients F E.fullValue y (i-1) :=
  inducing_shift F E.fullValue hp (u := id) rfl E.full_t y i

theorem full_zero (hp : Raises F (fun y ↦ Columns.s • y)) (y : Y) :
    inducingCoefficients F E.fullValue (Columns.s • y) = 0 := by
  funext i
  exact inducing_shift F E.fullValue hp (u := fun _ ↦ 0) rfl E.full_s y i

theorem full_scaled_lie (hd : ∀ x, Raises F (E.D x)) (x : Q.g) (y : Y) (i : ℤ) :
    inducingCoefficients F E.fullValue (E.D x y) i =
      E.ambient.fibre.D x (inducingCoefficients F E.fullValue y (i-1)) :=
  inducing_shift F E.fullValue (hd x) (map_zero _) (E.full_lie x) y i

theorem full_scaled_compact (hk : ∀ g n y, F n (E.ρ g y) = E.ρ g (F n y))
    (g : G) (y : Y) (i : ℤ) :
    inducingCoefficients F E.fullValue (E.ρ g y) i =
      E.ambient.fibre.K g (inducingCoefficients F E.fullValue y i) :=
  inducing_preserve F E.fullValue (hk g) (map_zero _) (E.full_compact g) y i

end BMSZ.Theory.LeviExtension.LocalEvaluation
