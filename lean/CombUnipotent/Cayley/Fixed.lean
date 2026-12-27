import CombUnipotent.Cayley.Correspondence
import CombUnipotent.Orbit.ClassCycles

/-! # Identification of the signed diagram equivalence with Kostant–Sekiguchi on each fibre -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

def includeGraded (O : atShape C xs) : orbits C :=
  ⟨O.val,atShape_sub C xs O.prop⟩

def includeReal : RealClasses C xs → imaginaryOrbits C :=
  Quotient.lift (fun x : RealMatrices C xs ↦
    (⟨orbit C.realGroup (imaginary x.val),x.val,x.prop.1,x.prop.2.nilpotent,rfl⟩ :
      imaginaryOrbits C))
    (fun _ _ h ↦ Subtype.ext (equal.mpr (imaginary_iff.mpr h)))

theorem includeReal_injective : Function.Injective (includeReal (C := C) (xs := xs)) := by
  intro u v
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      intro he
      exact Quotient.sound (imaginary_iff.mp (equal.mp (congrArg Subtype.val he)))

theorem includeReal_matrix {T : Module.End ℂ V} (h : RealElement C T) (hc : HasColumns T xs) :
    (includeReal (RealClasses.ofMatrix h hc)).val = orbit C.realGroup (imaginary T) := rfl

theorem fixed_agrees (hs : RowType C s 0) (R : RealClasses C xs) :
    correspondence hs (includeGraded (ofReal hs xs R)) = includeReal R := by
  obtain ⟨t,hc,hr,hx⟩ := simultaneous hs R
  have ho : includeGraded (ofReal hs xs R) = graded t := by
    rw [← hr]
    exact Subtype.ext (t.fixed_shape hs hc).symm
  rw [ho,on_triple,← hr]
  rfl

theorem fixed_iff (hs : RowType C s 0) (O : atShape C xs) (R : RealClasses C xs) :
    correspondence hs (includeGraded O) = includeReal R ↔ ofReal hs xs R = O := by
  rw [← fixed_agrees hs R, (correspondence hs).injective.eq_iff]
  exact ⟨fun h ↦ Subtype.ext ((congrArg Subtype.val h).symm),fun h ↦ congrArg _ h.symm⟩

end KS

end BMSZ.Cayley
