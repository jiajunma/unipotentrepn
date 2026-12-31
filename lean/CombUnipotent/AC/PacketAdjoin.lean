import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketSymmetric

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {L : Type} [Finite L] {f : L → Pair s}

/-- Adjoining a missing pair preserves separation. -/
theorem adjoin_separated (hf : ∀ i j, Same (f i) (f j) → i = j) (M : Pair s) (h : ∀ i, ¬ Same (f i) M) : ∀ i j : Option L, Same (i.elim M f) (j.elim M f) → i = j := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (h j (same_symm hij)).elim
  | some i =>
    cases j with
    | none => exact (h i hij).elim
    | some j => exact congrArg some (hf i j hij)

end BMSZ.AC.PacketDescent
