import CombUnipotent.Howe.CenterSpaceChange

/-!
# Conjugation of both full isometry actions

The algebra map is defined on the universal enveloping algebra.
Intertwining all the isometries keeps both orthogonal components.
-/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation

open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} {m : ℕ} {f : Family}
  (b : Adaptation P m f) (c : Adaptation Q m f)

open UniversalEnvelopingAlgebra BMSZ.AC.Symbols

def changeMap : algebra P →ₐ[ℂ] algebra Q :=
  lift ℂ ((ι ℂ).comp (b.lieChange c))

theorem changeMap_gen (X : matrixLie P) :
    b.changeMap c (ι ℂ X) = ι ℂ (b.lieChange c X) :=
  lift_ι_apply ℂ _ X

theorem changeMap_return : (c.changeMap b).comp (b.changeMap c) = AlgHom.id ℂ _ := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change c.changeMap b (b.changeMap c (ι ℂ X)) = ι ℂ X
  rw [changeMap_gen,changeMap_gen,lieChange_return]

def algebraChange : algebra P ≃ₐ[ℂ] algebra Q :=
  AlgEquiv.ofAlgHom (b.changeMap c) (c.changeMap b) (c.changeMap_return b) (b.changeMap_return c)

theorem algebraChange_symm : (b.algebraChange c).symm = c.algebraChange b := rfl

theorem algebraChange_gen (X : matrixLie P) :
    b.algebraChange c (ι ℂ X) = ι ℂ (b.lieChange c X) :=
  b.changeMap_gen c X

def isometryChange (g : P.isometryGroup) : Q.isometryGroup := by
  refine ⟨((c.change b).trans g.val).trans (b.change c),?_⟩
  intro x y
  change Q.B (b.change c (g.val (c.change b x))) (b.change c (g.val (c.change b y))) = _
  rw [change_form,g.prop,change_form]

theorem isometryChange_apply (g : P.isometryGroup) (x : V) :
    (b.isometryChange c g).val (b.change c x) = b.change c (g.val x) := by
  change b.change c (g.val ((b.change c).symm (b.change c x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem lieChange_adjoint (g : P.isometryGroup) (X : matrixLie P) :
    b.lieChange c (AC.Isometry.adjoint g X) =
      AC.Isometry.adjoint (b.isometryChange c g) (b.lieChange c X) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (b.change c).surjective y
  obtain ⟨x,rfl⟩ := g.val.surjective x
  rw [lieChange_apply]
  change b.change c (g.val.conj X.val (g.val x)) =
    (b.isometryChange c g).val.conj (b.lieChange c X).val (b.change c (g.val x))
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
    ← isometryChange_apply b c g x,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,lieChange_apply,isometryChange_apply]

theorem algebraChange_twist (g : P.isometryGroup) (u : algebra P) :
    b.algebraChange c (AC.Isometry.twist g u) =
      AC.Isometry.twist (b.isometryChange c g) (b.algebraChange c u) := by
  have eq : (b.changeMap c).comp (AC.Isometry.action g) =
      (AC.Isometry.action (b.isometryChange c g)).comp (b.changeMap c) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change b.changeMap c (AC.Isometry.action g (ι ℂ X)) =
      AC.Isometry.action (b.isometryChange c g) (b.changeMap c (ι ℂ X))
    rw [AC.Isometry.action_gen,changeMap_gen,lieChange_adjoint,changeMap_gen,
      AC.Isometry.action_gen]
  exact DFunLike.congr_fun eq u

theorem algebraChange_fixed (u : algebra P) :
    (∀ g, AC.Isometry.twist g (b.algebraChange c u) = b.algebraChange c u) ↔
      ∀ g, AC.Isometry.twist g u = u := by
  constructor
  · intro h g
    apply (b.algebraChange c).injective
    rw [algebraChange_twist,h]
  · intro h g
    apply (c.algebraChange b).injective
    rw [algebraChange_twist,← algebraChange_symm,AlgEquiv.symm_apply_apply,h]

end BMSZ.Howe.JointTest.Adaptation
