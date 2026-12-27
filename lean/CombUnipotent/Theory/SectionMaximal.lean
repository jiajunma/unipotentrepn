import CombUnipotent.Theory.SectionSequence
import CombUnipotent.Theory.SectionSO
import CombUnipotent.Orbit.FlagDeterminant

/-! # The half-dimensional flag yields the two-orbit restriction sequence -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

open Langlands (pull)
open UnitaryLift (ShortExact)
variable {N : Type} [Group N] {i : H →* G}
    {B : Action N} {X : Action M} {Y : Action G} {Y' : Action H}
    {δ : G →* ℂ} {χ : M →* ℂ} {t : G} {f : H →* H}

namespace Kernel
variable [TopologicalSpace G] [TopologicalSpace H] (k : Kernel i δ)
include k

theorem conj_onto (ht : ∀ x, i (f x) = t * i x * t⁻¹) : Function.Surjective f := by
  intro x
  refine ⟨k.conjugate t⁻¹ x,k.embedding.injective ?_⟩
  rw [ht,k.conjugate_apply,inv_inv,mul_assoc t⁻¹,mul_inv_cancel_left,mul_inv_cancel_right]

theorem conj_eq (ht : ∀ x, i (f x) = t * i x * t⁻¹) : f = k.conjugate t := by
  ext x
  exact k.embedding.injective ((ht x).trans (k.conjugate_apply t x).symm)

end Kernel

namespace Restricted
variable (R : Restricted i (MonoidHom.id M) B X X Y Y' δ χ)

def Half : Prop := 2 * Module.finrank ℂ R.flag.P = Module.finrank ℂ R.flag.V

theorem half_det (h : R.Half) (q : R.Q) : δ q.val = 1 := by
  rw [R.flag.det]
  exact R.flag.null.det_stabilizer h (R.flag.iso _) (R.flag.stable q)

theorem sequence (h : R.Half) (ht : δ t = -1)
    (e : ∀ x, i (f x) = t * i x * t⁻¹) :
    Nonempty (ShortExact (pull f Y') (pull i Y) Y') := by
  let := R.gTop
  let := R.group
  let := R.hTop
  let := R.meas
  let := R.meas'
  let := R.kernel.embedding.isInducing.isTopologicalGroup i
  let c : Action.Match (pull (MonoidHom.id _) X) X :=
    GoodTower.matchOfEquiv (ContinuousLinearEquiv.refl ℂ X.V) (fun _ _ ↦ rfl)
  obtain ⟨o⟩ := (R.compatibility.fibre c).maps R.kernel R.orig R.sub (R.half_det h)
  rw [R.kernel.conj_eq e]
  exact ⟨o.exact ht R.orig.complete R.sub.complete⟩

end Restricted
end SmoothInduction

end BMSZ.Theory
