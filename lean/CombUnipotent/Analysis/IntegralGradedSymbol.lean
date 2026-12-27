import CombUnipotent.Analysis.IntegralMomentBoundary
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Symbols of commuting principal parts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

abbrev Coordinate (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.Dual ℂ (Module.End ℂ V)

namespace Symbol

variable (d : Coordinate V → Module.End ℂ X) (hd : ∀ a b, Commute (d a) (d b))

include hd in
theorem comm : IsMulCommutative (Algebra.adjoin ℂ (Set.range d)) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
  exact hd a b

def algebra (hd : ∀ a b, Commute (d a) (d b)) : Poly V →ₐ[ℂ] Module.End ℂ X :=
  let A := Algebra.adjoin ℂ (Set.range d)
  let : IsMulCommutative A := comm d hd
  letI : CommSemiring A := { (inferInstance : Semiring A) with
    mul_comm := fun a b ↦ Subtype.ext (setLike_mul_comm a.prop b.prop) }
  let f := fun t ↦ (⟨d t,Algebra.subset_adjoin (Set.mem_range_self t)⟩ : A)
  A.val.comp (MvPolynomial.aeval f)

theorem linear (a : Coordinate V) :
    algebra d hd (MvPolynomial.X a) = d a := by
  simp [algebra]

theorem scalar (c : ℂ) :
    algebra d hd (MvPolynomial.C c) = c • (LinearMap.id : Module.End ℂ X) := by
  change algebra d hd (algebraMap ℂ (Poly V) c) = _
  rw [AlgHom.commutes]
  rfl

theorem intertwine (e : Coordinate V → Module.End ℂ Y)
    (he : ∀ a b, Commute (e a) (e b))
    (T : X →ₗ[ℂ] Y) (ht : ∀ a x, T (d a x) = e a (T x)) (p : Poly V) (x : X) :
    T (algebra d hd p x) = algebra e he p (T x) := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p t hp => simp [linear,hp,ht]

end Symbol

end BMSZ.Analysis.SectionTen.Moment
