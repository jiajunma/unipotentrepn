import CombUnipotent.Analysis.SymplecticSumParts

/-! # Aligning an arbitrary adapted frame with the two real summands -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}

namespace OrthogonalSum
open CompactFrame

variable {l m n : ℕ} (A : Kernel.Orth l m n)

variable (d : OrthogonalSum D Q R) [FiniteDimensional ℂ X]
  [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W]
  (a : P.IsHoweDual Q) (b : R.IsHoweDual P) (c : D.IsHoweDual P)

variable (F : Adapted (P.howeSpace Q a) l) (J : Adapted (R.howeSpace P b) m)
  (K : Adapted (D.howeSpace P c) n)

def vectors (L : Adapted P l) : Phase l →ₗ[ℝ] X :=
  (L.e.toLinearMap.restrictScalars ℝ).comp inc

def alignment : Phase n →ₗ[ℝ] Phase n :=
  realPart.comp <| (K.e.symm.toLinearMap.restrictScalars ℝ).comp <|
    ((d.combine (P := P)).restrictScalars ℝ).comp <|
      ((vectors F).comp (leftPart A)).prod ((vectors J).comp (rightPart A))

theorem alignment_vec (x : Phase n) :
    K.vec (alignment A d a b c F J K x) =
      d.combine (P := P) (F.vec (leftPart A x),J.vec (rightPart A x)) := by
  refine K.recover (v := d.combine (P := P) (F.vec (leftPart A x),J.vec (rightPart A x))) ?_
  change D.homJ P _ = _
  rw [d.real_combine]
  exact congrArg (d.combine (P := P)) (Prod.ext (F.fixed _) (J.fixed _))

theorem alignment_metric (x y : Phase n) :
    ⟪alignment A d a b c F J K x,alignment A d a b c F J K y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [K.inner,alignment_vec,alignment_vec,d.metric_combine a b c,
    Complex.add_re,← F.inner,← J.inner,part_metric]

theorem alignment_turn (x : Phase n) :
    alignment A d a b c F J K (turn n x) = turn n (alignment A d a b c F J K x) := by
  apply K.injective
  rw [K.vec_turn,alignment_vec,alignment_vec,left_turn,right_turn,F.vec_turn,J.vec_turn]
  change d.combine (P := P) (-P.homL Q _,-R.homL P _) = -D.homL P _
  rw [d.quarter_combine a,← map_neg (d.combine (P := P))]
  rfl

def align : Phase n ≃ₗᵢ[ℝ] Phase n :=
  let S := (alignment A d a b c F J K).isometryOfInner (alignment_metric A d a b c F J K)
  LinearIsometryEquiv.ofSurjective S (LinearMap.injective_iff_surjective.mp S.injective)

include F J K in
theorem rotation :
    ∃ k : CompactFrame.K n, ∀ x,
      K.vec (U k x) = d.combine (P := P) (F.vec (leftPart A x),J.vec (rightPart A x)) := by
  obtain ⟨k,hk⟩ := CompactFrame.onto (align A d a b c F J K) (alignment_turn A d a b c F J K)
  refine ⟨k,fun x ↦ ?_⟩
  rw [hk]
  exact alignment_vec A d a b c F J K x

end OrthogonalSum
end BMSZ.Analysis.Symplectic
