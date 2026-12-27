import CombUnipotent.Analysis.StarCompactFamily
import CombUnipotent.Analysis.TensorCongr

/-! # Equivariance and bijectivity after passing to integral quotients -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {ι G E F : Type*} [Fintype ι] {U V X : ι → Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] {A : G → Pairing E F}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, TopologicalSpace (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, TopologicalSpace (V i)]
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
  {B : ∀ i, Pairing (U i) (V i)} {a : ∀ i, G → U i →L[ℂ] U i}
  {p : ∀ i, CompletedTensor E (U i) →L[ℂ] X i}

namespace IntegralTests
open CompletedTensor

variable {D : Type*} {s : ∀ i, D → U i →L[ℂ] U i} {t : ∀ i, D → X i →L[ℂ] X i}

omit [Fintype ι] in
theorem Tracks.together (ht : ∀ i, Tracks (p i) (s i) (t i)) :
    Tracks (IntegralTests.together p) (piAct s) (piAct t) := by
  intro k z
  ext i
  rw [together_apply]
  change p i _ = t i k (p i (component i z))
  rw [← ht i]
  congr 1
  let idE := ContinuousLinearMap.id ℂ E
  have he : (component (E := E) (U := U) i).comp (map idE (piAct s k)) =
      (map idE (s i k)).comp (component i) := by
    apply CompletedTensor.ext
    intro x u
    simp only [component,ContinuousLinearMap.comp_apply,CompletedTensor.map_pure]
    rfl
  exact DFunLike.congr_fun he z

end IntegralTests

section
variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}

namespace IntegralTests
open CompletedTensor
variable {D : Type*} (I : IntegralTests dg A B a p) (J : IntegralTests dg A C b q)
  (e : U ≃L[ℂ] W) (ht : Exhausts e.toContinuousLinearMap B C) (hf : ∀ g u, e (a g u) = b g (e u))
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

include I J ht hf in
/-- The map on the integral quotients is determined on representatives. -/
theorem iso (hs : Tracks p s t) (hs' : Tracks q s' t') (he : ∀ k u, e (s k u) = s' k (e u)) :
    ∃ d : X ≃L[ℂ] Y,
      (∀ x, d (p x) = q (map (ContinuousLinearMap.id ℂ E) e.toContinuousLinearMap x)) ∧
      ∀ k x, d (t k x) = t' k (d x) := by
  obtain ⟨d,hi,hd,ha⟩ := injection I J ht hf hs hs' he
  let F := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ E) e
  have h : IsQuotientMap (d ∘ p) := by
    rw [show (d ∘ p) = q ∘ F from funext hd]
    exact (J.opened.isQuotientMap q.continuous J.onto).comp F.toHomeomorph.isQuotientMap
  have hu : IsQuotientMap d := IsQuotientMap.of_comp p.continuous d.continuous h
  let d' := LinearEquiv.ofBijective d.toLinearMap ⟨hi,hu.surjective⟩
  have hc : Continuous d'.symm := hu.continuous_iff.mpr (by
    change Continuous (d'.symm ∘ d')
    simp only [Function.comp_def,d'.symm_apply_apply]
    exact continuous_id)
  exact ⟨⟨d',d.continuous,hc⟩,hd,ha⟩

end IntegralTests
end
end BMSZ.Analysis.StarExact
