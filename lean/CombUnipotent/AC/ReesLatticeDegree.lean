import CombUnipotent.AC.ReesLatticeLie
import CombUnipotent.AC.ReesFamilyGrading
import CombUnipotent.LeviExtension.LiftGrading

/-! # Grading of a lattice stable under the homogeneous projections
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)

theorem lattice_degree (F : ℕ → End ℂ Y)
    (hf : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    (hg : CompactLift.Graded F P)
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hD : ∀ x, Raises F (D x)) :
    familyGrading (scalar P Columns.t) (scalar P Columns.s) (latticeLie D hd) P := by
  let E : ℕ → End ℂ P := fun n ↦
    (F n).restrict (p := P.restrictScalars ℂ) (q := P.restrictScalars ℂ) (fun y hy ↦ hg y hy n)
  refine ⟨E,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨n,hn⟩ := hf y.val
    refine ⟨n,Subtype.ext ?_⟩
    change (∑ i ∈ Finset.range n, E i y : P).val = y.val
    rw [Submodule.coe_sum]
    exact hn
  · exact ⟨fun y ↦ Subtype.ext ((hp 0).1 y.val),
      fun n y ↦ Subtype.ext ((hp 0).2 n y.val)⟩
  · exact ⟨fun y ↦ Subtype.ext ((hp 1).1 y.val),
      fun n y ↦ Subtype.ext ((hp 1).2 n y.val)⟩
  · exact fun x ↦ ⟨fun y ↦ Subtype.ext ((hD x).1 y.val),
      fun n y ↦ Subtype.ext ((hD x).2 n y.val)⟩

end BMSZ.AC.Rees
