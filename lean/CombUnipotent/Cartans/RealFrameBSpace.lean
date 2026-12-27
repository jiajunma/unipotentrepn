import CombUnipotent.Cartans.RealMatrixDelta
import CombUnipotent.Cartans.RealMatrixFamilies

/-! # The type B table on the computed ClassicalSpace and Cartan decomposition -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix RealMatrix.Imaginary Orbit Symbols Cartans Continuation
variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K] (o : Orders xs p q)

def spaceChoices (x : Cartan p q) : RootsAt x :=
  fromSpace (positive x) ((o x).symm.trans (Fintype.equivFin _))

theorem spaceChoices_eq : spaceChoices o = choices o := by
  funext x
  exact fromSpace_eq _ _

theorem space_covariant (x : Cartan p q) : Covariant (spaceChoices o x) :=
  fromSpace_covariant _ _

theorem standard_classes (x : Cartan p q) (a b : Parameter (o x) (spaceChoices o x)) :
    point b = point a ↔ equivalent (positive x) a b := point_iff _ (space_covariant o x) a b

theorem standard_cross (x : Cartan p q) (a b : Parameter (o x) (spaceChoices o x))
    (u : IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I) :
    u • point a = point b ↔
      ∃ c, Cross u a c ∧ equivalent (positive x) b c := by
  simp only [cross_iff,← standard_classes]
  exact ⟨fun h ↦ ⟨_,rfl,h⟩,fun ⟨c,hc,he⟩ ↦ by subst c; exact he⟩

theorem standard_fixed (x : Cartan p q) (a : Parameter (o x) (spaceChoices o x))
    (u : IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I) :
    u ∈ Stab a ↔ ∃ c, Cross u a c ∧ equivalent (positive x) a c :=
  standard_cross o x a a u

variable (h : DualOrbit xs (root .B)) (D : K ≃* integralPair xs .B)
  (hz : Form xs .B (p,q))

theorem space_table :
    table o (spaceChoices o) (space_covariant o) h D =
      table o (choices o) (choices_covariant o) h D := by
  have he (d : ∀ x : Cartan p q, RootsAt x) (hd : ∀ x, Covariant (d x)) (he : d = choices o) :
      table o d hd h D = table o (choices o) (choices_covariant o) h D := by
    subst d
    rfl
  exact he _ _ (spaceChoices_eq o)

theorem computed (i : Branch) :
    Nonempty ((table (coordinateOrder h hz) (spaceChoices (coordinateOrder h hz))
      (space_covariant (coordinateOrder h hz)) h D).Geometry (finiteTable h i D hz)) := by
  rw [space_table]
  exact real_geometry h i D hz rfl

end BMSZ.Counting.CartanB.Langlands
