import CombUnipotent.Analysis.QuotientDualTarget
import CombUnipotent.Analysis.DoubleAction

/-! # The comparison (7.7) intertwines the two target representations -/

noncomputable section
namespace BMSZ.Analysis.Iterations
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}



variable {K : Type*} [Group K] [IsTopologicalAddGroup J]
  (I : Iterations dh dg P Q D M N) (T : Positive.Target K C)

/-- The remaining group acts on the reverse inner quotient. Its covariance
holds for every translated pairing, not just at the base point. -/
def reverseTarget : Positive.Target K (I.target.reduced N (Move.const C i)) where
  act := T.onQuotient (I.target.step i)
  dual := T.onRight (I.target.step i)
  covariant k g x y := by
    obtain ⟨x,rfl⟩ := (I.target.form i).ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := (I.target.form i).flip.ker.mkQ_surjective y
    exact T.invariant (I.target.step g) k x y

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

theorem intertwines_target {φ : I.LeftLift ≃L[ℂ] I.RightLift}
    (hφ : ∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x))
    (k x) : φ (T.onQuotient I.left k x) =
      (I.reverseTarget T).onQuotient I.right k (φ x) :=
  I.intertwines ⟨T.act k,T.dual k⁻¹⟩ (fun g ↦ T.adjoint_coeff k g) hφ x

theorem proposition_7_4_target [SFinite dh] [SFinite dg] (Ω : DoubleIntegral dh dg A B C) :
    ∃ φ : I.LeftLift ≃L[ℂ] I.RightLift,
      (∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x)) ∧
      (∀ k x, φ (T.onQuotient I.left k x) = (I.reverseTarget T).onQuotient I.right k (φ x)) ∧
      ∀ k y, φ.symm ((I.reverseTarget T).onQuotient I.right k y) =
        T.onQuotient I.left k (φ.symm y) := by
  obtain ⟨φ,hφ⟩ := I.identify Ω I.open_left I.open_right
  refine ⟨φ,hφ,I.intertwines_target T hφ,fun k y ↦ ?_⟩
  apply φ.injective
  rw [φ.apply_symm_apply,I.intertwines_target T hφ,φ.apply_symm_apply]

end BMSZ.Analysis.Iterations
