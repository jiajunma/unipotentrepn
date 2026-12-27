import CombUnipotent.Cartans.RealMatrixQSwitch
import CombUnipotent.Theory.CentralPfaffian

/-! # The unsigned reference value in Harish-Chandra coordinates -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

open Analysis.SectionTen.InductionStep
open Neutral
variable {xs : DualPart} {I : Type} [Fintype I]

/-- The absolute coordinates, with multiplicity, of twice a half-neutral point. -/
def Weights (xs : DualPart) (x : I → ℤ) : Prop :=
  Multiset.map (fun i ↦ (x i).natAbs) Finset.univ.val = (Neutral.parameter xs : Multiset ℕ)

theorem Weights.unsigned {x : I → ℤ} (h : Weights xs x) :
    positiveProduct x = Theory.Pfaffian.value xs := by
  let f := fun i : ℕ ↦ (i : ℂ) / 2
  have he := congrArg (fun m : Multiset ℕ ↦ (m.map f).prod) h
  change (Multiset.map (fun i ↦ f (x i).natAbs) Finset.univ.val).prod = _
  rw [Multiset.map_map] at he
  exact he.trans (by simp [Theory.Pfaffian.value,Center.point,values,f,Function.comp_def])

theorem Weights.size {x : I → ℤ} (h : Weights xs x) :
    Fintype.card I = xs.sum / 2 := by
  simpa using congrArg Multiset.card h

theorem Weights.nonzero {x : I → ℤ} (h : Weights xs x)
    (hd : xs.sum % 2 = 0) (hv : ∀ a ∈ xs, a % 2 = 0) (i : I) : x i ≠ 0 := by
  have hp : positiveProduct x ≠ 0 := by
    rw [h.unsigned]
    exact (Theory.Pfaffian.very_even xs hd).mpr hv
  intro he
  exact (prod_ne_zero_iff.mp hp i (mem_univ _)) (by simp [he])

end BMSZ.Counting.RealMatrix.QuaternionOrientation
