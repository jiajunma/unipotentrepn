import CombUnipotent.Analysis.ThetaMetric
import CombUnipotent.Analysis.ThetaChange

/-!
# The integrated inner product on compact finite source vectors

Prescribe both the invariant form and the smooth contragredient.
Only the first source vector in the Hermitian pairing needs to be
compact finite. The two oscillator vectors are arbitrary Schwartz
vectors.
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
open Heisenberg.TensorIdentification SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar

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
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (ho : Overconvergent S A π J) {F : Form E} (h : UnitaryForm (fun g ↦ π g) F)

omit [Nontrivial E] in
include h in
theorem matching_finite {d : A.CoverData} (b : Contragredient d π σ J) {x : E} (hx : FiniteOrbit A.native.K.subtype π x) :
    ∃ w : Matching.domain F J, Matching.first F J w = x := by
  obtain ⟨v,hv⟩ := b.match_finite (b.left.unitary_dual h) hx.conjugate
  exact ⟨⟨(x,toBar v),fun y ↦ (hv y).symm⟩,rfl⟩

include b s hs ho h

theorem integral_evaluation :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K ∧
      ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
        K (I.form.ker.mkQ (pureTensor x u)) (I.form.ker.mkQ (pureTensor y v)) =
          ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg := by
  obtain ⟨K,hK,he⟩ := prescribed_matching I b s hs ho h
  refine ⟨K,hK,?_⟩
  intro x hx y u v
  obtain ⟨w,hw⟩ := matching_finite h b hx
  let t := pureTensor (Matching.second F J w) (bar u)
  have eq : K (I.form.ker.mkQ (pureTensor x u)) (I.form.ker.mkQ (pureTensor y v)) =
      I.form (pureTensor y v) t := by
    have hc : Continuous (fun z : E ↦ pureTensor z v) :=
      continuous_pureTensor.comp (continuous_id.prodMk continuous_const)
    refine (b.first_dense h).induction_on (p := fun z ↦
      K (I.form.ker.mkQ (pureTensor x u)) (I.form.ker.mkQ (pureTensor z v)) =
        I.form (pureTensor z v) t) y
      (isClosed_eq (hK.continuous.comp (continuous_const.prodMk
        (I.form.ker.continuous_mkQ.comp hc)))
        (I.continuous_form.comp (hc.prodMk continuous_const))) (fun a ↦ ?_)
    have ht := he (pureTensor w u) (pureTensor a v)
    rw [Matching.tensor_pure,Matching.tensor_pure,hw,CompletedTensor.conjMap_pure] at ht
    exact ht
  rw [eq]
  dsimp only [t]
  rw [I.formula]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change J (π g y) (Matching.second F J w) * P.ω.coeff (1,g) v (bar u) = _
  rw [← Matching.represents,hw]

include b' in
theorem integral_change_evaluation :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K ∧
      ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
        K (I'.form.ker.mkQ (pureTensor x u)) (I'.form.ker.mkQ (pureTensor y v)) =
          ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg' := by
  obtain ⟨_,_,_,L,_⟩ := P.unitary_contragredient b hs ⟨F,h⟩ ho dg'
  exact (integral_property_iff L I' b b' (fun R r ↦
    ∃ K, UnitaryForm (fun t ↦ r t) K ∧ ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
      K (R.mkQ (pureTensor x u)) (R.mkQ (pureTensor y v)) =
        ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg')).mp
    (integral_evaluation L b s hs ho h)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
