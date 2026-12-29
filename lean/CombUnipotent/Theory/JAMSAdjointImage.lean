import CombUnipotent.Theory.JAMSAutomorphisms
import CombUnipotent.Theory.JAMSUniqueLift

/-! # Image of the full action in the matrix definition of adjoint automorphisms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem fullAction_gen {f : Family} {n : ℕ} (g : f.fullGroup n) (x : f.Lie n) :
    f.fullAction n g (ι ℂ x) = ι ℂ (onLie g x) := by exact lift_gen g x

theorem fullAction_adjoint {f : Family} {n : ℕ} (g : f.fullGroup n) :
    Adjoint (f.fullAction n g) := by
  refine ⟨g.val, g.property, fun x ↦ ?_⟩
  exact ⟨onLie g x, onLie_intertwines g x, lift_gen g x⟩

theorem adjoint_iff {f : Family} {n : ℕ} (a : f.U n ≃ₐ[ℂ] f.U n) :
    Adjoint a ↔ ∃ g : f.fullGroup n, f.fullAction n g = a := by
  constructor
  · rintro ⟨G, hG, h⟩
    let g : f.fullGroup n := ⟨G, hG⟩
    refine ⟨g, ?_⟩
    have ha : a.toAlgHom = liftAction g := lift_unique g a.toAlgHom h
    apply AlgEquiv.ext
    intro u
    change liftAction g u = a u
    exact (DFunLike.congr_fun ha u).symm
  · rintro ⟨g, rfl⟩
    refine ⟨g.val, g.property, ?_⟩
    intro x
    refine ⟨onLie g x, onLie_intertwines g x, ?_⟩
    change liftAction g (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (onLie g x)
    exact lift_gen g x

theorem fullAction_scalar {f : Family} {n : ℕ} (g : f.fullGroup n) {c : ℂ} (hc : g.val.val = c • (1
    : Mat n)) :
    f.fullAction n g = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  change liftAction g x = x
  exact DFunLike.congr_fun (isometry_scalars_fix g hc) x

end BMSZ.Theory.Paper.JAMS.Family
