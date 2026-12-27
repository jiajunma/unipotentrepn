import CombUnipotent.Theory.SectionFlagDet
import CombUnipotent.Theory.SectionFibre

/-! # Restriction of the full determinant to the smaller Levi group -/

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

open Module LinearMap BMSZ.ClassicalSpace

/-- The block on the smaller group is read on P-perp modulo P.
The Levi lift to the product can be a set-theoretic section. -/
structure FlagAction (Q : Subgroup G) (j : Q → H) (δ : G →* ℂ) (χ : H →* ℂ) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  C : ClassicalSpace V
  P : Submodule ℂ V
  null : C.Null P
  g : G →* (V ≃ₗ[ℂ] V)
  iso : ∀ a, g a ∈ C.isometryGroup
  stable : ∀ (q : Q), ∀ x ∈ P, g q.val x ∈ P
  W : Type
  [add' : AddCommGroup W]
  [mod' : Module ℂ W]
  [fin' : FiniteDimensional ℂ W]
  r : H →* (W ≃ₗ[ℂ] W)
  e : Levi.Middle P (C.B.orthogonal P) ≃ₗ[ℂ] W
  middle : ∀ (q : Q) x,
    e (Levi.quotientEnd (T := (g q.val).toLinearMap) (stable q)
      (preserve_perp (iso q.val) (stable q)) x) = r (j q) (e x)
  det : ∀ a, δ a = (g a).toLinearMap.det
  det' : ∀ h, χ h = (r h).toLinearMap.det

attribute [instance] FlagAction.add FlagAction.mod FlagAction.fin
  FlagAction.add' FlagAction.mod' FlagAction.fin'

namespace FlagAction
variable {Q : Subgroup G} {j : Q → H} {δ : G →* ℂ} {χ : H →* ℂ}
    (F : FlagAction Q j δ χ)
include F

theorem quadratic (a : G) : δ a * δ a = 1 := by
  rw [F.det]
  exact mul_self_eq_one_iff.mpr (det_isometry (F.iso a))

theorem residual (q : Q) : δ q.val = χ (j q) := by
  rw [F.det,F.det',det_middle F.null (F.iso q.val) (F.stable q)]
  let M := Levi.quotientEnd (T := (F.g q.val).toLinearMap) (F.stable q)
    (preserve_perp (F.iso q.val) (F.stable q))
  have h : F.e.toLinearMap ∘ₗ M ∘ₗ F.e.symm.toLinearMap = (F.r (j q)).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (F.middle q (F.e.symm x)).trans (congrArg (F.r (j q)) (F.e.apply_symm_apply x))
  rw [← h,det_conj]

end FlagAction
end SmoothInduction

end BMSZ.Theory
