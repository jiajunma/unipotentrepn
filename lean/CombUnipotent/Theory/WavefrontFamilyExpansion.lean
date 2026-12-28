import CombUnipotent.Theory.WavefrontAppendix

/-! # Presenting the top part of a wavefront cycle by actual matrices -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  {ys : DualPart} (m : OrbitCycle hp.adapted.space ys)

/-- Choose one real matrix above each class of nonzero coefficient.
This presents the top cycle, without asserting that lower terms vanish
in the character expansion. -/
def topExpansion : Expansion hp ys where
  ι := ↥m.support
  N i := i.val.out.val
  coeff i := m i.val
  real i := i.val.out.prop.1
  below i j := (i.val.out.prop.2 j).le

theorem top_restrict (i : m.support) :
    restrictSource hp ys ((topExpansion hp m).real i) = Finsupp.single i.val 1 := by
  have h : HasColumns ((topExpansion hp m).N i) ys := i.val.out.prop.2
  rw [restrictSource,dite_eq_left h]
  exact congrArg (fun x ↦ Finsupp.single x (1 : ℤ)) (Quotient.out_eq i.val)

theorem top_expansion : top hp (topExpansion hp m) = m := by
  trans ∑ i : m.support, m i.val • Finsupp.single i.val 1
  · exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun x ↦ m i.val • x) (top_restrict hp m i)
  ext z
  rw [sum_apply]
  by_cases hz : z ∈ m.support
  · rw [Finset.sum_eq_single_of_mem (⟨z,hz⟩ : m.support) (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ z := fun e ↦ hi (Subtype.ext e)
      simp [hne]
  · rw [show m z = 0 from Finsupp.notMem_support_iff.mp hz]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ z := fun e ↦ hz (e ▸ i.prop)
    simp [hne]

end WavefrontRow
end BMSZ.Theory
