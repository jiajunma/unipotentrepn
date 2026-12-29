import CombUnipotent.Homogeneous.ClassicalNormalization

/-! # One fixed compact cover at each classical signature -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]

open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic
variable {u : Cover (group C b) C}
  (hu : u.rep = (SquareRoot.cover C b 0).rep)
  (hc : Correction u (SquareRoot.root C b))

/-- Fix one vacuum on each space, independent of the neighboring spaces
in a descent chain. Its inverse is the genuine half determinant. -/
def dataCover (C : ClassicalSpace V) (b : Analysis.Kind) : Cover (group C b) C :=
  SquareRoot.cover C b (if b = .M then -1 else 0)

theorem dataCover_vacuum (g : group C b) :
    (dataCover C b).vacuum g * SquareRoot.root C b g = 1 := by
  by_cases h : b = .M
  · rw [dataCover,SquareRoot.vacuum,ite_eq_left h,SquareRoot.line,ite_eq_left h,
      zpow_neg_one,inv_mul_cancel₀ (char_nonzero _ _)]
  rw [dataCover,SquareRoot.vacuum,ite_eq_right h,zpow_zero,SquareRoot.trivial _ _ h,
    MonoidHom.one_apply,one_mul]

theorem dataCover_correction (C : ClassicalSpace V) (b : Analysis.Kind) :
    Correction (dataCover C b) (SquareRoot.root C b) :=
  ⟨0,fun g ↦ by rw [dataCover_vacuum,zpow_zero]⟩

theorem dataCover_classical (C : ClassicalSpace V) (b : Analysis.Kind) :
    AC.ClassicalCover (dataCover C b) :=
  covered_classical rfl (dataCover_correction C b)

theorem dataCover_deck (C : ClassicalSpace V) :
    (dataCover C .M).vacuum (deck C) = -1 := by
  have h := dataCover_vacuum (deck C)
  rw [show SquareRoot.root C .M (deck C) = -1 from rfl] at h
  simpa using congrArg Neg.neg h

end BMSZ.Homogeneous
