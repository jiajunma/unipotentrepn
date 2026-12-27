import CombUnipotent.Theory.GoodParameterPaper
import CombUnipotent.Theory.InductionCycleDomain

/-! # The same real group at good and mixed parameters -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

/-- A parameter with a nonempty bad part, including pure bad parity.
No restriction on the existence of the inducing parabolic is imposed. -/
structure Key where
  xs : DualPart
  s : Kind
  z : Signs
  orbit : DualOrbit xs (root s)
  form : Counting.Form xs s z
  mixed : ¬OrbitInput xs (root s)

theorem Key.ext {k l : Key} (hr : k.xs = l.xs) (hs : k.s = l.s)
    (hz : k.z = l.z) : k = l := by
  cases k
  cases l
  simp_all

/-- Only the size of this auxiliary good-parity partition matters.
It selects the group coordinates used by the original catalog. -/
theorem same_size {xs : DualPart} {γ : RootType} (h : DualOrbit xs γ) :
    ∃ ys : DualPart, OrbitInput ys γ ∧ ys.sum = xs.sum := by
  have hs := h.size
  by_cases ht : oddRows γ = true
  · refine ⟨List.replicate xs.sum 1,⟨List.Pairwise.sortedGE
      (List.pairwise_replicate.mpr (.inr le_rfl)),?_,?_,?_,?_⟩,?_⟩
    · intro x hx
      rw [(List.mem_replicate.mp hx).2]
      decide
    · intro x hx _
      rw [(List.mem_replicate.mp hx).2,ht]
      rfl
    · rintro rfl
      simpa using hs
    · rintro rfl
      simpa using hs
    · simp
  · have he : xs.sum % 2 = 0 := by
      rw [hs,ite_eq_right]
      rintro rfl
      exact ht rfl
    refine ⟨List.replicate (xs.sum/2) 2,⟨List.Pairwise.sortedGE
      (List.pairwise_replicate.mpr (.inr le_rfl)),?_,?_,?_,?_⟩,?_⟩
    · intro x hx
      rw [(List.mem_replicate.mp hx).2]
      decide
    · intro x hx _
      rw [(List.mem_replicate.mp hx).2,Bool.eq_false_iff.mpr ht]
      rfl
    · rintro rfl
      exact (ht rfl).elim
    · rintro rfl
      exact (ht rfl).elim
    · simp
      omega

namespace Key
variable (k : Key)

def witness : Parameter where
  xs := (same_size k.orbit).choose
  s := k.s
  z := k.z
  orbit := (same_size k.orbit).choose_spec.1
  form := by
    refine ⟨?_,k.form.allowed⟩
    rw [k.form.dimension]
    have eq (ys : DualPart) (he : ys.sum = k.xs.sum) :
        orbitDim k.xs (root k.s) = orbitDim ys (root k.s) := by
      cases root k.s <;> simp [orbitDim,he]
    exact eq _ (same_size k.orbit).choose_spec.2

theorem size : k.witness.xs.sum = k.xs.sum := (same_size k.orbit).choose_spec.2

theorem valid : Parameter.Valid k.s k.z := k.witness.valid

end Key

end BMSZ.Theory.MixedParameter
