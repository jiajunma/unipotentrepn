import CombUnipotent.Howe.SourceDetection
import CombUnipotent.Howe.SourceEquivalence
import CombUnipotent.Howe.OpenTensor

/-!
# The smooth source isotypic quotient of the oscillator

Use the full lift on the contragredient input, in target-first
order. The isomorphism is normalized by all contractions to pure
coinvariant classes. This statement also covers the zero full lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {J : Pairing X.V U.V} [PolynormableSpace ℂ U.V]
  (a : Contragredient P.source (operators X) (operators U) J)
  (sx : X.Simple) (su : U.Simple)

include sx su

theorem isotypic_projection :
    ∃! f : P.howePair.W.V →L[ℂ] (tensor (P.fullObject (operators U)) X).V,
      P.howePair.W.Intertwines (tensor (P.fullObject (operators U)) X) f ∧
      Function.Surjective f ∧ IsOpenMap f ∧ f.ker = P.sourceKernel X ∧
      ∀ w u, dualSlice (P := P) a (P.fullProjection_cw U a.right) u (f w) =
        (differences P.ω (operators U)).mkQ (pureTensor u w) := by
  let hy := P.fullProjection_cw U a.right
  obtain ⟨f,⟨he,hs,ho,hf⟩,hu⟩ := open_tensor a (P.fullProjection U) hy sx su
  refine ⟨f,⟨he,hs,ho,?_,hf⟩,fun g hg ↦ hu g ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.2⟩⟩
  ext w
  erw [sourceKernel_iff (P := P) a w]
  change f w = 0 ↔ ∀ u, (P.fullProjection U).restrict.B u w = 0
  constructor
  · intro h u
    rw [← hf,h]
    exact map_zero _
  intro h
  exact dualSlice_separates (P := P) a hy _ _ (fun u ↦
    (hf w u).trans ((h u).trans (map_zero _).symm))

theorem smooth_isotypic :
    ∃! e : (P.sourceQuotient X).V ≃L[ℂ] (tensor (P.fullObject (operators U)) X).V,
      (∀ g v, e ((P.sourceQuotient X).act g v) =
        (tensor (P.fullObject (operators U)) X).act g (e v)) ∧
      ∀ w u, dualSlice (P := P) a (P.fullProjection_cw U a.right) u (e (P.sourceProjection X w)) =
        (differences P.ω (operators U)).mkQ (pureTensor u w) := by
  obtain ⟨f,⟨he,hs,ho,hk,hf⟩,_⟩ := isotypic_projection a sx su
  obtain ⟨e,⟨ht,hr⟩,_⟩ := P.source_equivalence X f he hs ho hk
  refine ⟨e,⟨ht,fun w u ↦ ?_⟩,?_⟩
  · rw [hr,hf]
  rintro t ⟨_,h⟩
  apply ContinuousLinearEquiv.ext
  funext v
  obtain ⟨w,rfl⟩ := P.sourceProjection_onto X v
  rw [hr]
  exact dualSlice_separates (P := P) a (P.fullProjection_cw U a.right) _ _
    (fun u ↦ (h w u).trans (hf w u).symm)

include a in
theorem source_isomorphic :
    Isomorphic (P.sourceQuotient X) (tensor (P.fullObject (operators U)) X) := by
  obtain ⟨e,⟨he,_⟩,_⟩ := smooth_isotypic a sx su
  exact ⟨e,he⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
