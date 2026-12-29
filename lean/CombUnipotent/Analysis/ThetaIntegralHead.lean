import CombUnipotent.Analysis.ThetaSimpleHead
import CombUnipotent.Analysis.ThetaChange

/-!
# Positive integral lifts realize the simple head in all ranks

An overconvergence estimate on one smooth contragredient suffices for
every other realization carrying the integral. The nonvanishing of
the integral quotient is a separate hypothesis.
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

open BMSZ.Analysis.Positive RootDensity Symplectic.Two ActualMargins

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

variable [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))

include s

omit [IsTopologicalAddGroup V] in
theorem integral_simple_head (a : CasselmanWallach P.source π)
    [Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker)]
    (hk : ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K) :
    Positive.Irreducible (fun t ↦ ((Symplectic.target P.ω).onQuotient I t).toLinearMap) ∧
      ∃ M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M ∧
        (∀ N : Invariant (full P.ω π), N < whole (full P.ω π) → N ≤ M) ∧
        (∀ z, (differences P.ω π).mkQ z ∈ M.val ↔ z ∈ I.form.ker) ∧
        ∀ f : LiftSpace P.ω π →L[ℂ] (CompletedTensor E (Model P.dim) ⧸ I.form.ker),
          (∀ z, f ((differences P.ω π).mkQ z) = I.form.ker.mkQ z) →
          f.toLinearMap.ker = M.val := by
  obtain ⟨K,hK⟩ := hk
  have j := integral_joint I
  have t := P.positive_quotient a s j hK
  obtain ⟨M,hm,hu,he⟩ := j.full_head a s t
  have h (z) : (differences P.ω π).mkQ z ∈ M.val ↔ z ∈ I.form.ker :=
    (he z).trans (Submodule.Quotient.mk_eq_zero I.form.ker)
  refine ⟨t,M,hm,hu,h,fun f hf ↦ ?_⟩
  ext x
  obtain ⟨z,rfl⟩ := (differences P.ω π).mkQ_surjective x
  change f ((differences P.ω π).mkQ z) = 0 ↔ _
  rw [hf]
  exact (he z).symm

include b b'

theorem integral_change_head (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (h : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J)
    [Nontrivial (CompletedTensor E (Model P.dim) ⧸ I'.form.ker)] :
    (∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K) ∧
      Positive.Irreducible (fun t ↦ ((Symplectic.target P.ω).onQuotient I' t).toLinearMap) ∧
      ∃ M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M ∧
        (∀ N : Invariant (full P.ω π), N < whole (full P.ω π) → N ≤ M) ∧
        ∀ z, (differences P.ω π).mkQ z ∈ M.val ↔ z ∈ I'.form.ker := by
  have hk := unitary_change_pairing I' b b' hs h ho
  obtain ⟨t,M,hm,hu,he,_⟩ := integral_simple_head I' s b.left hk
  exact ⟨hk,t,M,hm,hu,he⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
