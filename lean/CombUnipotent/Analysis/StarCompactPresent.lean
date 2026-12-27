import CombUnipotent.Analysis.StarCompactIso

/-! # The output action and passage through an intermediate isomorphism -/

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
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

namespace IntegralTests
open CompletedTensor

/-- These statements specify a quotient via its integration rule on representatives.
The kernel itself is never part of the input. -/
def Presents (dg : Measure G) (A : G → Pairing E F) (B : Pairing U V)
    (a : G → U →L[ℂ] U) (s : D → U →L[ℂ] U) (t : D → X →L[ℂ] X) : Prop :=
  ∃ p : CompletedTensor E U →L[ℂ] X, Nonempty (IntegralTests dg A B a p) ∧ Tracks p s t

theorem Presents.twist (P : Presents dg A B a s t)
    [ContinuousConstSMul ℂ U] [ContinuousConstSMul ℂ X] (χ : D → ℂ)
    {A' : G → Pairing E F} {a' : G → U →L[ℂ] U}
    (he : ∀ g x u y v, A' g x y * B (a' g u) v = A g x y * B (a g u) v) :
    Presents dg A' B a' (fun k ↦ χ k • s k) (fun k ↦ χ k • t k) := by
  obtain ⟨p,⟨I⟩,hp⟩ := P
  refine ⟨p,⟨I.shift he⟩,fun k z ↦ ?_⟩
  let idE := ContinuousLinearMap.id ℂ E
  have h : map idE (χ k • s k) = χ k • map idE (s k) := by
    apply CompletedTensor.ext
    intro x u
    change map idE (χ k • s k) (pureTensor x u) = χ k • map idE (s k) (pureTensor x u)
    rw [CompletedTensor.map_pure,CompletedTensor.map_pure]
    exact map_smul (CompletedTensor.pure (idE x)) (χ k) (s k u)
  rw [h]
  change p (χ k • map idE (s k) z) = χ k • t k (p z)
  rw [map_smul,hp]

theorem Presents.change (P : Presents dg A C b s' t)
    (e : U ≃L[ℂ] W) (hf : ∀ g u, e (a g u) = b g (e u))
    (hs : ∀ k u, e (s k u) = s' k (e u)) :
    Presents dg A (C.comp e.toLinearEquiv.toLinearMap) a s t := by
  obtain ⟨p,⟨I⟩,hp⟩ := P
  let R := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ E) e
  let q := p.comp R.toContinuousLinearMap
  refine ⟨q,⟨⟨I.onto.comp R.surjective,I.opened.comp R.isOpenMap,
    fun x ↦ I.entry (R x),?_,fun z ↦ I.last (R z),fun z ↦ I.zero (R z),?_,?_⟩⟩,?_⟩
  · intro y v
    obtain ⟨L,hL⟩ := I.first y v
    exact ⟨L.comp R.toContinuousLinearMap,fun z ↦ hL _⟩
  · intro x u y v
    change Integrable (fun g ↦ A g x y * C (e (a g u)) v) dg
    simp_rw [hf]
    exact I.absolute _ _ _ _
  · intro x u y v
    change I.entry (R (pureTensor x u)) y v = ∫ g, A g x y * C (e (a g u)) v ∂dg
    simp only [R,congr_pure,ContinuousLinearEquiv.refl_apply,I.pure,hf]
  · intro k z
    let idE := ContinuousLinearMap.id ℂ E
    have h : R.toContinuousLinearMap.comp (map idE (s k)) =
        (map idE (s' k)).comp R.toContinuousLinearMap := by
      apply CompletedTensor.ext
      intro x u
      simp [idE,R,hs]
    change p (R (map idE (s k) z)) = t k (p (R z))
    exact (congrArg p (DFunLike.congr_fun h z)).trans (hp _ _)

theorem Presents.equiv (P : Presents dg A B a s t) (Q : Presents dg A C b s' t')
    (e : U ≃L[ℂ] W) (ht : Exhausts e.toContinuousLinearMap B C)
    (hf : ∀ g u, e (a g u) = b g (e u)) (he : ∀ k u, e (s k u) = s' k (e u)) :
    ∃ d : X ≃L[ℂ] Y, ∀ k x, d (t k x) = t' k (d x) := by
  obtain ⟨p,⟨I⟩,hp⟩ := P
  obtain ⟨q,⟨J⟩,hq⟩ := Q
  obtain ⟨d,_,hd⟩ := I.iso J e ht hf hp hq he
  exact ⟨d,hd⟩

end IntegralTests

section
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

theorem Presents.sum {D : Type*} {s : ∀ i, D → U i →L[ℂ] U i} {t : ∀ i, D → X i →L[ℂ] X i}
    (P : ∀ i, Presents dg A (B i) (a i) (s i) (t i)) :
    Presents dg A (sumPair B) (piAct a) (piAct s) (piAct t) := by
  choose p hp using P
  exact ⟨together p,⟨joined fun i ↦ (hp i).1.some⟩,Tracks.together fun i ↦ (hp i).2⟩

end IntegralTests
end
end BMSZ.Analysis.StarExact
