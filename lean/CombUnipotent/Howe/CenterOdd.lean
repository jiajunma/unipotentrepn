import CombUnipotent.Howe.CenterOrientation

/-!
# Odd orthogonal and zero-dimensional groups

Negation has negative determinant in odd dimension but acts
trivially by conjugation. Thus the component calculation gives full
invariance in this case without any root coordinates.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open BMSZ.AC BMSZ.AC.Isometry BMSZ.Theory
open scoped Classical Topology
open Filter Graded Symbols UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

def minus (Q : ClassicalSpace V) : Q.isometryGroup :=
  ⟨LinearEquiv.neg ℂ,fun x y ↦ by simp⟩

theorem minus_action (Q : ClassicalSpace V) : AC.Isometry.action (minus Q) = AlgHom.id ℂ _ := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change AC.Isometry.action (minus Q) (ι ℂ X) = ι ℂ X
  have he : adjoint (minus Q) X = X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change -(X.val (-x)) = X.val x
    rw [map_neg,neg_neg]
  rw [action_gen,he]

variable [FiniteDimensional ℂ V]

theorem minus_sign (Q : ClassicalSpace V) :
    orientation (minus Q) = (-1 : ℂ) ^ finrank ℂ V := by
  have h : (positive Q).S.eigenspace 1 = ⊤ := by
    ext x
    simp [positive_grading]
  rw [orientation,gradeDet,h]
  have hs : Stable (minus Q).val ⊤ := fun _ _ ↦ trivial
  have he : hs.auto.toLinearMap = (-1:ℂ) • LinearMap.id := by
    ext x
    simp [Stable.auto,minus]
  rw [hs.det,he,LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_top]

theorem odd_center (ho : Odd (finrank ℂ V)) (x : Subalgebra.center ℂ (algebra Q))
    (g : Q.isometryGroup) : twist g x.val = x.val :=
  generated_center ((minus_sign Q).trans ho.neg_one_pow) x
    (DFunLike.congr_fun (minus_action Q) _) g

theorem empty_center (hz : finrank ℂ V = 0) (x : Subalgebra.center ℂ (algebra Q))
    (g : Q.isometryGroup) : twist g x.val = x.val := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hz
  have e : g = 1 := Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)
  rw [e,twist_one]

end BMSZ.Howe.CenterIndex
