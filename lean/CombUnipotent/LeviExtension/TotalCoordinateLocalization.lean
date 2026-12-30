import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.TotalParameterUnit
import CombUnipotent.LeviExtension.TotalCoefficient
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Localize the target along the top polynomial parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Localize the target along the top polynomial parameter. -/
theorem total_coordinate_localization (hcd : c * d = 1) :
    IsLocalization.Away
      ((MvPolynomial.aeval (totalCoefficient u c d)).rangeRestrict
        (MvPolynomial.X (none : Option (Dual ℂ X)) :
          MvPolynomial (Option (Dual ℂ X)) ℂ))
      (target u c d) := by
  let f : MvPolynomial (Option (Dual ℂ X)) ℂ →ₐ[ℂ] target u c d :=
    MvPolynomial.aeval (totalCoefficient u c d)
  let T : MvPolynomial (Option (Dual ℂ X)) ℂ :=
    MvPolynomial.X (none : Option (Dual ℂ X))
  change IsLocalization (Submonoid.powers (f.rangeRestrict T)) (target u c d)
  have hmapT :
      algebraMap f.range (target u c d) (f.rangeRestrict T) = f T := rfl
  have hT : IsUnit (algebraMap f.range (target u c d) (f.rangeRestrict T)) := by
    rw [hmapT]
    exact total_parameter_unit (u := u) (c := c) (d := d) hcd
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := hy
    change IsUnit (algebraMap f.range (target u c d)
      ((f.rangeRestrict T) ^ n))
    simpa only [map_pow] using hT.pow n
  · intro z
    obtain ⟨n, p, hp⟩ :=
      total_coordinate_fraction (u := u) (c := c) (d := d) hcd z
    change z * (f T) ^ n = f p at hp
    refine ⟨⟨f.rangeRestrict p,
      ⟨(f.rangeRestrict T) ^ n, n, rfl⟩⟩, ?_⟩
    change z * algebraMap f.range (target u c d)
        ((f.rangeRestrict T) ^ n) =
      algebraMap f.range (target u c d) (f.rangeRestrict p)
    have hnum :
        algebraMap f.range (target u c d) (f.rangeRestrict p) = f p := rfl
    rw [map_pow, hmapT, hnum]
    exact hp
  · intro x y hxy
    have hxy' : x = y := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : target u c d ↦ z.val) hxy
    refine ⟨1, ?_⟩
    simpa using hxy'

end BMSZ.Theory.LeviExtension.Effective
