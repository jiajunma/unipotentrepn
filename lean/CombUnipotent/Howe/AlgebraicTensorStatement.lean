import CombUnipotent.Howe.AlgebraicCriterion

/-!
# One signed trace relation on every algebraic factor

The polynomial is chosen before both invariant subspaces and the
realization of their quotient. Equal subspaces are allowed.
-/

noncomputable section
namespace BMSZ.AC.HC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
open Polynomial
open Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)

def TensorRelation : Prop :=
  ClassicalCover s → ∀ F : Layers V X, Good F M.K →
    (∀ u, F.act u = M.D (direction Q u)) → FiniteTypes M.K →
    ∀ (R : Signature) (A : CartanAxes Q R),
      (∀ k, Commute (A.tensor M.realD) (homAction (definingCompact s) M.onCompact k)) ∧
      (∀ Z : real Q, Commute (A.tensor M.realD) (diagonal Z.val (M.realD Z))) ∧
      (∀ U : M.Parts, ∀ f ∈ maps V U.val, A.tensor M.realD f ∈ maps V U.val) ∧
      ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval (A.tensor M.realD) p = 0 ∧
        ∀ (U W : M.Parts), U ≤ W → ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y]
          (D : Factor U.val W.val Y), aeval ((D.hom V).op (A.tensor M.realD)) p = 0

theorem tensor_relation_on_factors : M.TensorRelation := by
  intro hs F hF ha hf R A
  obtain ⟨p,hp,he⟩ := M.tensor_relation A hs.sheets hf (M.good_ascending hF ha)
  refine ⟨M.tensor_onCompact A,M.tensor_commutator A,M.tensor_parts A,p,hp,he,?_⟩
  intro U W _ Y _ _ D
  exact (D.hom V).annihilator ⟨M.tensor_parts A U,M.tensor_parts A W⟩
    fun f _ ↦ DFunLike.congr_fun he f

end BMSZ.AC.HC
