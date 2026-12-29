import CombUnipotent.Howe.SourceQuotient

/-!
# Recognizing the source quotient by its kernel

An open surjection of product representations with the common source
kernel identifies the actual quotient action with its codomain.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.InducedUnitary Symplectic

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) (X : Action A.G)

theorem source_equivalence {Z : Action (S.G × A.G)}
    (f : P.howePair.W.V →L[ℂ] Z.V) (hf : P.howePair.W.Intertwines Z f)
    (hs : Function.Surjective f) (ho : IsOpenMap f) (hk : f.ker = P.sourceKernel X) :
    ∃! e : (P.sourceQuotient X).V ≃L[ℂ] Z.V,
      (∀ g v, e ((P.sourceQuotient X).act g v) = Z.act g (e v)) ∧
      ∀ w, e (P.sourceProjection X w) = f w := by
  let N := P.sourceKernel X
  let p := P.sourceProjection X
  let t : (P.sourceQuotient X).V →L[ℂ] Z.V := N.liftQL f hk.ge
  have hi : Function.Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨w,rfl⟩ := P.sourceProjection_onto X v
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hk.le (LinearMap.mem_ker.mpr hv))
  have ht : Function.Surjective t := by
    intro z
    obtain ⟨w,rfl⟩ := hs z
    exact ⟨p w,rfl⟩
  let i := LinearEquiv.ofBijective t.toLinearMap ⟨hi,ht⟩
  have hc : Continuous i.symm := by
    apply (ho.isQuotientMap f.continuous hs).continuous_iff.mpr
    exact p.continuous.congr fun w ↦ (i.symm_apply_apply (p w)).symm
  let e : (P.sourceQuotient X).V ≃L[ℂ] Z.V :=
    { toLinearEquiv := i
      continuous_toFun := t.continuous
      continuous_invFun := hc }
  refine ⟨e,⟨?_,fun _ ↦ rfl⟩,?_⟩
  · intro g v
    obtain ⟨w,rfl⟩ := P.sourceProjection_onto X v
    exact hf g w
  rintro r ⟨_,hr⟩
  apply ContinuousLinearEquiv.ext
  funext v
  obtain ⟨w,rfl⟩ := P.sourceProjection_onto X v
  exact hr w

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
