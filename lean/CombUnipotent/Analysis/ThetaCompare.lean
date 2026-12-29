import CombUnipotent.Analysis.ThetaKernel

/-!
# Canonical comparison of the integral theta quotients

Every representative is fixed. In particular the two projections
out of the full lift commute with this topological isomorphism.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

theorem quotient_identity {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {M N : Submodule ℂ X} (h : M = N) :
    ∃! e : (X ⧸ M) ≃L[ℂ] (X ⧸ N), ∀ z, e (M.mkQ z) = N.mkQ z := by
  subst N
  refine ⟨ContinuousLinearEquiv.refl ℂ _,fun _ ↦ rfl,?_⟩
  intro e he
  ext x
  obtain ⟨z,rfl⟩ := M.mkQ_surjective x
  exact he z

include b b'

theorem integral_equiv :
    ∃! e : (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ≃L[ℂ]
        (CompletedTensor E (Model P.dim) ⧸ I'.form.ker),
      (∀ z, e (I.form.ker.mkQ z) = I'.form.ker.mkQ z) ∧
      ∀ g z, e ((Symplectic.target P.ω).onQuotient I g z) =
        (Symplectic.target P.ω).onQuotient I' g (e z) := by
  obtain ⟨e,he,hu⟩ := quotient_identity (integral_kernel_eq I I' b b')
  refine ⟨e,⟨he,?_⟩,fun a ha ↦ hu a ha.1⟩
  intro g z
  obtain ⟨w,rfl⟩ := I.form.ker.mkQ_surjective z
  rw [he]
  exact he ((Symplectic.target P.ω).onTensor E g w)

theorem integral_projections :
    ∃ e : (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ≃L[ℂ]
        (CompletedTensor E (Model P.dim) ⧸ I'.form.ker),
      (∀ z, e (I.form.ker.mkQ z) = I'.form.ker.mkQ z) ∧
      (∀ g z, e ((Symplectic.target P.ω).onQuotient I g z) =
        (Symplectic.target P.ω).onQuotient I' g (e z)) ∧
      ∀ (f : LiftSpace P.ω π →L[ℂ] (CompletedTensor E (Model P.dim) ⧸ I.form.ker))
        (f' : LiftSpace P.ω π →L[ℂ] (CompletedTensor E (Model P.dim) ⧸ I'.form.ker)),
        (∀ z, f ((differences P.ω π).mkQ z) = I.form.ker.mkQ z) →
        (∀ z, f' ((differences P.ω π).mkQ z) = I'.form.ker.mkQ z) →
        ∀ x, e (f x) = f' x := by
  obtain ⟨e,⟨he,ht⟩,_⟩ := integral_equiv I I' b b'
  refine ⟨e,he,ht,fun f f' hf hf' x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (differences P.ω π).mkQ_surjective x
  rw [hf,hf',he]

theorem integral_nonzero_iff :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
      Nontrivial (CompletedTensor E (Model P.dim) ⧸ I'.form.ker) := by
  rw [integral_kernel_eq I I' b b']

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
