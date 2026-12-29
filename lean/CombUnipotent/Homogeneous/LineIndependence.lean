import CombUnipotent.Homogeneous.LineCoefficients

/-! # Independence of the actual admissible line classes with complex coefficients -/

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

def lineCoefficient (e : Stabilizer.Data s O) : Classes (familyBundles s O) →ₗ[ℂ] ℂ :=
  (FunLike.evalLinearMap ℂ (Cycle.Datum s (O.matrix e.1) →₀ ℂ) e.2).comp (readLine hs e.1)

theorem lineCoefficient_self (e : Stabilizer.Data s O) :
    lineCoefficient hs e (linePoint hs e) = 1 := by
  rcases e with ⟨i,e⟩
  change readLine hs i (linePoint hs ⟨i,e⟩) e = _
  rw [readLine_single,Finsupp.single_eq_same]

theorem lineCoefficient_other {e f : Stabilizer.Data s O} (h : f ≠ e) :
    lineCoefficient hs e (linePoint hs f) = 0 := by
  rcases e with ⟨i,e⟩
  rcases f with ⟨j,f⟩
  change readLine hs i (linePoint hs ⟨j,f⟩) e = _
  by_cases hij : i = j
  · subst j
    have hef : e ≠ f := fun he ↦ h (congrArg (Sigma.mk i) he.symm)
    rw [readLine_single,Finsupp.single_eq_of_ne hef]
  rw [readLine_other hs f hij]
  rfl

theorem linePoint_independent : LinearIndependent ℂ (linePoint (O := O) hs) := by
  apply linearIndependent_iff'.mpr
  intro t a h e he
  have hr := congrArg (lineCoefficient hs e) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem e he] at hr
  · rwa [map_smul,lineCoefficient_self,smul_eq_mul,mul_one] at hr
  intro f _ hf
  rw [map_smul,lineCoefficient_other hs hf,smul_zero]

theorem line_sum_injective :
    Function.Injective (Finsupp.linearCombination ℂ (linePoint (O := O) hs)) :=
  linePoint_independent hs

end BMSZ.Homogeneous
