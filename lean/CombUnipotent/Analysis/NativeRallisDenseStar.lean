import CombUnipotent.Analysis.NativeRallisInduced
import CombUnipotent.Analysis.TensorQuotientMap

/-!
# A dense embedding of the two quotients defined by integrals

Only the map on the displayed tensor factor is assumed to have dense
range. Compact comparison supplies the equality of the two radicals.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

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
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

namespace IntegralTests
open CompletedTensor

theorem Presents.dense_injection [IsTopologicalAddGroup E] [IsTopologicalAddGroup W]
    (P : Presents dg A B a s t) (Q : Presents dg A C b s' t')
    (ht : Exhausts f B C) (hd : DenseRange f)
    (hf : ∀ g u, f (a g u) = b g (f u)) (he : ∀ k u, f (s k u) = s' k (f u)) :
    ∃ d : X →L[ℂ] Y, Function.Injective d ∧ DenseRange d ∧
      ∀ k x, d (t k x) = t' k (d x) := by
  obtain ⟨p,⟨I⟩,hp⟩ := P
  obtain ⟨q,⟨J⟩,hq⟩ := Q
  obtain ⟨d,hi,hm,he'⟩ := I.injection J ht hf hp hq he
  refine ⟨d,hi,?_,he'⟩
  have h := map_denseRange_of_denseRange (ContinuousLinearMap.id ℂ E) f
    Function.surjective_id.denseRange hd
  intro y
  refine closure_mono ?_ (J.onto.denseRange.comp h q.continuous y)
  rintro _ ⟨z,rfl⟩
  exact ⟨p z,hm z⟩

end IntegralTests
end BMSZ.Analysis.StarExact
