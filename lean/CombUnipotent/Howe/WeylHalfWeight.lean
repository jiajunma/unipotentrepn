import CombUnipotent.Howe.VacuumCurve
import CombUnipotent.Howe.SheetVelocity

/-!
# The half weight on a real compact curve

The square of the vacuum line is a signed power of the positive
determinant. Compare its derivative with the algebraic Cayley curve
and use continuity at the identity to recover the original line.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis.SectionTen.Moment Module
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit ClassicalSpace.PolarOrbit.Infinitesimal

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [FiniteDimensional ℂ V] {D : ClassicalSpace V} {s : Cover G D}

theorem vacuum_on_curve (hs : ClassicalCover s) (n : ℤ)
    (hv2 : ∀ g, s.vacuum g ^ 2 = gradeDet D (s.rep g) 1 ^ n)
    (A : D.k) (c : ℝ → G) (hc : c 0 = 1)
    (hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u A.val) 0) :
    HasDerivAt (fun z ↦ s.vacuum (c z))
      ((n : ℂ) * LinearMap.trace ℂ _ (D.positiveAction A) / 2) 0 := by
  have hp : A.val ∈ central D 0 := mem_central.mpr ⟨A.prop,Commute.zero_right _⟩
  obtain ⟨k,hk⟩ := curve_exists s hp
  have htr : tr A.val (Module.End.eigenspace D.S 1) =
      LinearMap.trace ℂ _ (D.positiveAction A) := (stable_grade A.prop 1).trace
  have he (u : Coordinate V) : SameVelocity (fun z ↦ u (s.rep (k z)).toLinearMap)
      (fun z ↦ u (s.rep (c z)).toLinearMap) := by
    refine ⟨by simp only [Complex.ofReal_zero,hk.origin,hc],u A.val,?_,hm u⟩
    exact HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (k z)).toLinearMap)
      (by simpa only [Complex.ofReal_zero] using curve_entry hk u)
  let w := (n : ℂ) * LinearMap.trace ℂ _ (D.positiveAction A)
  have h1 : HasDerivAt (fun z : ℝ ↦ s.vacuum (k z)^2) w 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z ↦ s.vacuum (k z)^2)
    simpa only [hv2,w,htr,Complex.ofReal_zero] using ((hk.grade hp 1).intPow n).derivative
  obtain ⟨p,hp'⟩ := hs.square
  have hq : SameVelocity (fun z : ℝ ↦ s.vacuum (k z)^2) (fun z ↦ s.vacuum (c z)^2) := by
    simpa only [hp'] using SameVelocity.polynomial he p
  obtain ⟨_,z,hz,ha⟩ := hq
  have h0 : s.vacuum (c 0) = 1 := by rw [hc,map_one]
  obtain ⟨_,y,hy,_⟩ := SameVelocity.square
    (f := fun z ↦ s.vacuum (c z)) (g := fun z ↦ s.vacuum (c z))
    ⟨rfl,z,ha,ha⟩ h0 h0 hv hv
  have e := ha.unique (by simpa only [pow_two] using hy.fun_mul hy :
    HasDerivAt (fun t ↦ s.vacuum (c t)^2) (y * s.vacuum (c 0) + s.vacuum (c 0) * y) 0)
  rw [h0,one_mul,mul_one] at e
  change HasDerivAt _ (w/2) _
  rw [h1.unique hz,e,show (y+y)/2 = y by ring]
  exact hy

end BMSZ.Theory.Paper.Howe
