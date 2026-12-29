import CombUnipotent.Howe.CompactPolarization
import CombUnipotent.Howe.CompactSourceKernel

/-!
# A split column for both quotients and the Haar integral

The two opposite grading inequalities suffice. A continuous left
inverse in the full quotient gives a continuous left inverse in
the integral model for the very same oscillator vector.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (P : SchrödingerPair S A)

include P in
theorem polarization_iff :
    (∃ T ∈ S.space.polarization A.space, Function.Surjective T) ↔
      A.sig.p ≤ S.sig.q ∧ A.sig.q ≤ S.sig.p := by
  have e : S.space.IsHoweDual A.space := P.model.howe
  rw [ClassicalSpace.polarization_surjective_iff e,
    S.native.matched.signature,A.native.matched.signature]

variable [CompactSpace A.G] (hπ : Genuine A.native.defining π)
  (h : A.sig.p ≤ S.sig.q ∧ A.sig.q ≤ S.sig.p)
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (a : Contragredient P.source π σ J)

include a hπ h I

theorem compact_integral_column :
    ∃ (u : Model P.dim) (R : LiftSpace P.ω π →L[ℂ] E)
        (T : (CompletedTensor E (Model P.dim) ⧸ I.form.ker) →L[ℂ] E),
      (∀ x, R ((differences P.ω π).mkQ (pureTensor x u)) = x) ∧
      (∀ x, T (I.form.ker.mkQ (pureTensor x u)) = x) ∧
      ∀ z, T (I.form.ker.mkQ z) = R ((differences P.ω π).mkQ z) := by
  obtain ⟨u,R,hR⟩ := P.compact_surjective_column hπ (P.polarization_iff.mpr h) a.left
  obtain ⟨e,⟨he,_⟩,_⟩ := compact_equiv I a
  have ht (z) : R (e.symm (I.form.ker.mkQ z)) = R ((differences P.ω π).mkQ z) := by
    rw [← he,e.symm_apply_apply]
  exact ⟨u,R,R.comp e.symm.toContinuousLinearMap,hR,fun x ↦ (ht _).trans (hR x),ht⟩

theorem compact_integral_nonzero [Nontrivial E] :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) := by
  obtain ⟨u,_,T,_,hT,_⟩ := P.compact_integral_column hπ h I a
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact ⟨I.form.ker.mkQ (pureTensor x u),0,fun e ↦
    hx ((hT x).symm.trans ((congrArg T e).trans (map_zero _)))⟩

theorem compact_integral_test :
    ∃ u : Model P.dim, ∀ x : E, x ≠ 0 → ∃ y v,
      (∫ g, J (π g x) y * P.ω.coeff (1,g) u v ∂dg) ≠ 0 := by
  obtain ⟨u,_,T,_,hT,_⟩ := P.compact_integral_column hπ h I a
  refine ⟨u,fun x hx ↦ ?_⟩
  by_contra! hz
  let f : CompletedTensor V (Model P.dim) →L[ℂ] ℂ :=
    ⟨I.form (pureTensor x u),I.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  have he : f = 0 := by
    apply CompletedTensor.ext
    intro y v
    change I.form (pureTensor x u) (pureTensor y v) = 0
    rw [I.formula]
    exact hz y v
  have hk : I.form.ker.mkQ (pureTensor x u) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (congrArg ContinuousLinearMap.toLinearMap he)
  exact hx ((hT x).symm.trans ((congrArg T hk).trans (map_zero _)))

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
