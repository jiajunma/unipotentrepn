import CombUnipotent.Homogeneous.LineClass
import CombUnipotent.Analysis.IntegralCycleReflectionRecover

/-! # Complex coefficients that distinguish the orbit and the datum -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)

open scoped TensorProduct

def readLine (i : O.points) : Classes (familyBundles s O) →ₗ[ℂ] (Cycle.Datum s (O.matrix i) →₀ ℂ) :=
  (LinearMap.liftBaseChange ℂ (Stabilizer.coefficients (s := s) i)).comp
    (fibreComplex (classical_family O hs)).toLinearMap

def linePoint (e : Stabilizer.Data s O) : Classes (familyBundles s O) :=
  pureBundle (familyBundles s O) (orbitLine hs e.2)

theorem readLine_single (e : Cycle.Datum s (O.matrix i)) :
    readLine hs i (linePoint hs ⟨i,e⟩) = Finsupp.single e 1 := by
  change (LinearMap.liftBaseChange ℂ (Stabilizer.coefficients (s := s) i))
    (fibreComplex (classical_family O hs) (pureBundle (familyBundles s O) (orbitLine hs e))) = _
  rw [orbitLine_complex,LinearMap.liftBaseChange_tmul,one_smul,Stabilizer.coefficients_atom]

theorem readLine_other {j : O.points} (e : Cycle.Datum s (O.matrix j)) (h : i ≠ j) :
    readLine hs i (linePoint hs ⟨j,e⟩) = 0 := by
  change (LinearMap.liftBaseChange ℂ (Stabilizer.coefficients (s := s) i))
    (fibreComplex (classical_family O hs) (pureBundle (familyBundles s O) (orbitLine hs e))) = _
  rw [orbitLine_complex,LinearMap.liftBaseChange_tmul,one_smul,Stabilizer.coefficients_other e h]

theorem linePoint_injective : Function.Injective (linePoint (O := O) hs) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ he
  have ht := congrArg (readLine hs i) he
  rw [readLine_single] at ht
  by_cases h : i = j
  · subst j
    rw [readLine_single] at ht
    exact congrArg (Sigma.mk i) (Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0) ht)
  rw [readLine_other hs f h,Finsupp.single_eq_zero] at ht
  exact (one_ne_zero ht).elim

theorem linePoint_ne_zero (e : Stabilizer.Data s O) : linePoint hs e ≠ 0 := by
  rcases e with ⟨i,e⟩
  intro h
  have he := readLine_single hs e
  rw [h,map_zero,eq_comm,Finsupp.single_eq_zero] at he
  exact one_ne_zero he

end BMSZ.Homogeneous
