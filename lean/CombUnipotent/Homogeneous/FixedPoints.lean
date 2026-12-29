import CombUnipotent.Homogeneous.Corollary824

/-! # Coefficients on a fixed set of admissible orbit data -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

variable (hb : Realizes C b) {u : FixedData C b xs}

abbrev fixedLabel (z : fixedPoints C b xs) : MarkedPoint :=
  label (dataCover_classical C b) hb ((orbitRanks_placed C xs).index _)
    (dataCover_correction C b) z

abbrev fixedOrbit (z : fixedPoints C b xs) : (orbitRanks C xs).points :=
  baseOrbit (dataCover_classical C b) hb ((orbitRanks_placed C xs).index _) z

theorem fixedLabel_injective : Function.Injective (fixedLabel (xs := xs) hb) :=
  label_injective _ _ _ _

theorem fixedLabel_forget (z : fixedPoints C b xs) :
    forgetPoint (fixedLabel hb z) = (fixedOrbit hb z).val :=
  label_forget _ _ _ _ _

theorem fixedMarks_single (z : fixedPoints C b xs) (n : ℤ) :
    fixedMarks hb xs (Finsupp.single z n) = Finsupp.single (fixedLabel hb z) n :=
  Finsupp.mapDomain_single

theorem fixedMarks_coeff (u : FixedData C b xs) (z : fixedPoints C b xs) :
    fixedMarks hb xs u (fixedLabel hb z) = u z :=
  Finsupp.mapDomain_apply_of_injective (fixedLabel_injective hb) _ _

theorem fixedMarks_support (u : FixedData C b xs) (z : fixedPoints C b xs) :
    fixedLabel hb z ∈ (fixedMarks hb xs u).support ↔ z ∈ u.support := by
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,fixedMarks_coeff]

theorem fixedMarks_one (hm : MYD.MultiplicityFree (fixedMarks hb xs u)) :
    ∀ z ∈ u.support, u z = 1 := by
  intro z hz
  rw [← fixedMarks_coeff hb]
  exact hm.one _ ((fixedMarks_support hb u z).mpr hz)

theorem fixedOrbit_injective (hm : MYD.MultiplicityFree (fixedMarks hb xs u)) :
    Set.InjOn (fixedOrbit (xs := xs) hb) (↑u.support : Set (fixedPoints C b xs)) := by
  intro z hz w hw he
  apply fixedLabel_injective hb
  apply hm.inj ((fixedMarks_support hb u z).mpr hz) ((fixedMarks_support hb u w).mpr hw)
  rw [fixedLabel_forget,fixedLabel_forget,he]

end BMSZ.Homogeneous
