import CombUnipotent.LeviExtension.PencilOrbitChart
import CombUnipotent.LeviExtension.PencilOrbitEvaluation
import CombUnipotent.LeviExtension.WittPunctured

/-! # The chart and evaluation lemmas give the orbit point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}
    {Y : End ℂ V} {G : Type} [Group G] (s : Cover G Q)
    (L : ((U × U) × W) ≃ₗ[ℂ] V) (z : ℂ)

/-- The chart and evaluation lemmas give the orbit point. -/
theorem pencil_orbit_orbit (hx : X ∈ Q.p) (hy : Y ∈ Q.p) (hJ : J ∈ Q.p)
    (h : ∀ (a b : U) (w : W), X (F ((a, b), w)) = F ((a, -b), N w))
    (hj : ∀ (a b : U) (w : W), J (F ((a, b), w)) = F ((a, -b), 0))
    (hz : ∀ (a b : U) (w : W), Y (L ((a, b), w)) = L ((z • a, (-z) • b), N w))
    (hs : ∀ (a b : U) (w : W), Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (ht : ∀ (a b : U) (w : W), Q.S (L ((a, b), w)) = L ((D b, D a), R w))
    (hl : l ∈ Q.complexK) (he : l.conj J = grading hE)
    (y : End ℂ (middle Q E)) (hm : middleLift hE y = l.conj (X - J)) :
    ∃ g : G, Y = total hE s g z y := by
  obtain ⟨i, hi, hiY⟩ := pencil_orbit_chart F D R N L z hx hy hJ h hj hz hs ht
  exact pencil_orbit_evaluation (X := X - J) hE s i l hi hl y z he hm hiY

end BMSZ.Theory.LeviExtension.Effective
