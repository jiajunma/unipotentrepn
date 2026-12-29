import CombUnipotent.AC.ReesLatticeUnits
import CombUnipotent.AC.ReesLatticeLie

/-! # The scaled Lie and conjugation relations are inherited by the lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)

theorem lattice_bracket (b : L → L → L)
    (hb : ∀ x y, D x * D y - D y * D x = scalar Y Columns.t * D (b x y)) (x y : L) :
    latticeLie D hd x * latticeLie D hd y - latticeLie D hd y * latticeLie D hd x =
      scalar P Columns.t * latticeLie D hd (b x y) := by
  apply LinearMap.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun (hb x y) z.val)

variable {G : Type} [Group G] (ρ : G →* End Plane Y) (hr : Stable ρ P)

theorem lattice_covariance (w : G → L → L)
    (he : ∀ g x, D (w g x) * ρ g = ρ g * D x) (g : G) (x : L) :
    latticeLie D hd (w g x) * (latticeUnit ρ hr g : End Plane P) =
      (latticeUnit ρ hr g : End Plane P) * latticeLie D hd x := by
  apply LinearMap.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun (he g x) z.val)

end BMSZ.AC.Rees
