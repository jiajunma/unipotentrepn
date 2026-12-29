import CombUnipotent.LeviExtension.EffectiveTarget
import CombUnipotent.LeviExtension.EffectivePullback

/-! # The unit symbol as a module over the actual linear coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open MvPolynomial
variable {G S X : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup X] [Module ℂ X]
  [FiniteDimensional ℂ X] (u : G → S ⊗[ℂ] X)

def unitMap : MvPolynomial (Dual ℂ X) ℂ →ₐ[ℂ] target u 1 1 :=
  aeval (fun l ↦ ⟨_,inside_target u 1 1 l⟩)

theorem unitMap_entry (l : Dual ℂ X) :
    (unitMap u (MvPolynomial.X l)).val = fun g ↦ read l (u g) := by
  rw [unitMap,aeval_X]

theorem unitMap_onto : Function.Surjective (unitMap u) := by
  let f := (target u 1 1).val.comp (unitMap u)
  have he : target u 1 1 ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    rcases i with i|b
    · exact ⟨MvPolynomial.X ((Module.finBasis ℂ X).coord i),unitMap_entry u _⟩
    · cases b <;> exact ⟨1,map_one f⟩
  intro x
  obtain ⟨p,hp⟩ := he x.property
  exact ⟨p,Subtype.ext hp⟩

theorem unitMap_finite {Z : Type} [AddCommGroup Z] [Module (target u 1 1) Z]
    (h : Module.Finite (target u 1 1) Z) :
    letI := Module.compHom Z (unitMap u).toRingHom
    Module.Finite (MvPolynomial (Dual ℂ X) ℂ) Z :=
  pullback_finite _ (unitMap_onto u) h

end BMSZ.Theory.LeviExtension.Effective
