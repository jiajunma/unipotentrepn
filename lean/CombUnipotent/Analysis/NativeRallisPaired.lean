import CombUnipotent.Analysis.NativeRallisIntegral

/-!
# Both radicals of the scalar integral

Lift the left isomorphism through the two dual quotient maps. This gives an
equivalence with the smooth conjugate and identifies its bilinear pairing,
including the normalization, on all vectors.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual

variable {G E F V W Y : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : G →* (E →L[ℂ] E)} {π' : G →* (F →L[ℂ] F)}
  {σ : G →* (V →L[ℂ] V)} {σ' : G →* (W →L[ℂ] W)}
  {J : Pairing E V} {K : Pairing F W}

theorem PairedEquiv.of_right_quotients (h : Paired π σ J) (k : Paired π' σ' K)
    (e : E ≃L[ℂ] F) (he : ∀ g x, e (π g x) = π' g (e x))
    (v : Y →L[ℂ] V) (w : Y →L[ℂ] W)
    (hv : Function.Surjective v) (ov : IsOpenMap v)
    (hw : Function.Surjective w) (ow : IsOpenMap w)
    (hv' : ∀ x y, K (e x) (w y) = J x (v y)) :
    ∃ f : PairedEquiv π σ J π' σ' K, f.left = e ∧ ∀ y, f.right (v y) = w y := by
  have hk : v.toLinearMap.ker ≤ w.toLinearMap.ker := by
    intro y hy
    apply k.right
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change K (e x) (w y) = 0
    rw [hv',show v y = 0 from hy,map_zero]
  obtain ⟨f,hs,ho,hf⟩ := StarExact.through_open v.toLinearMap w.toLinearMap
    v.continuous hv ov w.continuous hw ow hk
  have H (x y) : K (e x) (f y) = J x y := by
    obtain ⟨z,rfl⟩ := hv y
    rw [show f (v z) = w z from hf z,hv']
  have hi : Function.Injective f := by
    intro y z hy
    apply h.ext
    intro x
    rw [← H,← H,hy]
  let b := LinearEquiv.ofBijective f.toLinearMap ⟨hi,hs⟩
  have hc : Continuous b.symm := (ho.isQuotientMap f.continuous hs).continuous_iff.mpr (by
    change Continuous (b.symm ∘ b)
    simp only [Function.comp_def,b.symm_apply_apply]
    exact continuous_id)
  refine ⟨⟨e,⟨b,f.continuous,hc⟩,H,he,?_⟩,rfl,hf⟩
  intro g y
  change f (σ g y) = σ' g (f y)
  apply k.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [H,h.adjoint,k.adjoint,← he,H]

end BMSZ.Analysis.QuotientDual

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Symplectic Symplectic.Two Heisenberg TensorIdentification
open QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open OscillatorChoice.Rallis
open OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2
  StarExact.full_smul

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)
  {a b c} (I : d.ScalarIntegral p a b c)

theorem scalar_paired (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    ∃ e : PairedEquiv (residual d.ambient) (conjugateAction (residual d.ambient))
        (conjugatePair (Average.haar d h))
        ((Symplectic.target (d.linearOscillator p)).onQuotient I)
        ((Symplectic.target (d.linearOscillator p)).onRight I) (Pairing.reduce I.form),
      (∀ x, e.left ((relations (Symplectic.source d.ambient)).mkQ x) =
        I.form.ker.mkQ (pureTensor 1 x)) ∧
      ∀ y, e.right (toBar ((relations (Symplectic.source d.ambient)).mkQ (bar y))) =
        I.form.flip.ker.mkQ (pureTensor 1 y) := by
  let N := relations (Symplectic.source d.ambient)
  let v : Model n →L[ℂ] Bar (Space d.ambient) := toBar.comp (N.mkQL.comp conjugation)
  let w := I.form.flip.ker.mkQL.comp (unit (Model n)).symm.toContinuousLinearMap
  have hw₀ (y : Model n) : w y = I.form.flip.ker.mkQ (pureTensor 1 y) :=
    congrArg I.form.flip.ker.mkQ (CompletedTensor.fixedLeft_apply _ _)
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x,hx⟩ := N.mkQ_surjective (ofBar y)
    exact ⟨bar x,by change toBar (N.mkQ (bar (bar x))) = y; rw [bar_bar,hx]; rfl⟩
  let t : Model n ≃ₜ Model n :=
    ⟨⟨bar,bar,bar_bar,bar_bar⟩,bar.continuous,bar.continuous⟩
  have ov : IsOpenMap v := N.isOpenMap_mkQ.comp t.isOpenMap
  have hw : Function.Surjective w :=
    I.form.flip.ker.mkQ_surjective.comp (unit (Model n)).symm.surjective
  have ow : IsOpenMap w :=
    I.form.flip.ker.isOpenMap_mkQ.comp (unit (Model n)).symm.isOpenMap
  obtain ⟨e,he,hi⟩ := d.scalar_summand p h I ha
  have hj := paired_conjugate (π := residual d.ambient)
    (Orbital.haar_unitary h (OscillatorChoice.phases p) (Classical.choice (d.rallis_plane h)) ha)
  have hk := QuotientDual.paired (Symplectic.target (d.linearOscillator p)) I
  have key (x y) : Pairing.reduce I.form (e x) (w y) =
      conjugatePair (Average.haar d h) x (v y) := by
    obtain ⟨x,rfl⟩ := N.mkQ_surjective x
    rw [he,hw₀]
    change I.form (pureTensor 1 x) (pureTensor 1 y) = Average.form d h (bar y) x
    rw [d.scalar_formula p h I,Average.formula,bar_bar]
  obtain ⟨f,hf,hg⟩ := PairedEquiv.of_right_quotients hj hk e hi v w hv ov hw ow key
  refine ⟨f,?_,fun y ↦ (hg y).trans (hw₀ y)⟩
  rw [hf]
  exact he

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
