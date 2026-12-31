import CombUnipotent.LeviExtension.PencilOrbitModel
import CombUnipotent.LeviExtension.PencilOrbitPositive
import CombUnipotent.LeviExtension.PencilOrbitNegative
import CombUnipotent.LeviExtension.WittMiddle

/-! # The model equivalence intertwines S and y -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}

/-- The model equivalence intertwines S and y. -/
theorem pencil_orbit_rank (hl : l ∈ Q.complexK) (he : l.conj J = grading hE)
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0))
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (hh : ∀ a b w, X (F ((a, b), w)) = F ((0, 0), N w))
    (y : End ℂ (middle Q E)) (hm : middleLift hE y = l.conj X) :
    ∃ r : W ≃ₗ[ℂ] ↥(middle Q E), (∀ w, hE.adapted.space.S (r w) = r (R w)) ∧ (∀ w, y (r w) = r (N w)) := by
  obtain ⟨r, hr⟩ := pencil_orbit_model hE F l he hj
  refine ⟨r, ?_, ?_⟩
  · exact pencil_orbit_positive (hE := hE) (F := F) (D := D) (R := R)
      (l := l) (hl := hl) (hs := hs) (r := r) (fr := hr)
  · exact pencil_orbit_negative (hE := hE) (F := F) (l := l) (N := N)
      (hh := hh) (y := y) (hm := hm) (r := r) (fr := hr)

end BMSZ.Theory.LeviExtension.Effective
