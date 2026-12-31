import CombUnipotent.LeviExtension.PencilOrbitLimit
import CombUnipotent.LeviExtension.PencilOrbitRank
import CombUnipotent.LeviExtension.PencilOrbitResidual
import CombUnipotent.LeviExtension.PencilOrbitNonzero
import CombUnipotent.LeviExtension.WittMiddle

/-! # Construct the middle-block operator and equivalence -/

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

/-- Construct the middle-block operator and equivalence. -/
theorem pencil_orbit_coefficient
    (hx : X ∈ Q.p) (hJ : J ∈ Q.p) (hl : l ∈ Q.complexK)
    (he : l.conj J = grading hE)
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0))
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w))
    (hn : IsNilpotent N) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
      middleLift hE y = l.conj (X - J) ∧
      ∃ r : W ≃ₗ[ℂ] ↥(middle Q E),
        (∀ w, hE.adapted.space.S (r w) = r (R w)) ∧
        (∀ w, y (r w) = r (N w)) := by
  obtain ⟨y, hyP, hyLift⟩ :=
    pencil_orbit_limit hE F l N hx hJ hl he hj h
  have hh := pencil_orbit_residual F N h hj
  obtain ⟨r, hrS, hrN⟩ :=
    pencil_orbit_rank (X := X - J) hE F D R l N hl he hj hs hh y hyLift
  obtain ⟨n, hnN⟩ := hn
  have hyn : y ^ n = 0 := pencil_orbit_nonzero N y r hrN n hnN
  exact ⟨y, hyP, ⟨n, hyn⟩, hyLift, r, hrS, hrN⟩

end BMSZ.Theory.LeviExtension.Effective
