import CombUnipotent.Analysis.StarCompactFunctor

/-! # Finite products of star integrals from the original factors -/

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

def sumPair (B : ∀ i, Pairing (U i) (V i)) : Pairing (∀ i, U i) (∀ i, V i) where
  toFun u :=
    { toFun := fun v ↦ ∑ i, B i (u i) (v i)
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.mul_sum] }
  map_add' x y := by ext v; simp [Finset.sum_add_distrib]
  map_smul' r x := by ext v; simp [Finset.mul_sum]

omit [∀ i, TopologicalSpace (U i)] [∀ i, TopologicalSpace (V i)] in
theorem sumPair_apply (u : ∀ i, U i) (v : ∀ i, V i) :
    sumPair B u v = ∑ i, B i (u i) (v i) := rfl

def piAct {D : Type*} (a : ∀ i, D → U i →L[ℂ] U i) (g : D) :=
  ContinuousLinearMap.piMap (fun i ↦ a i g)

def component (i : ι) :=
  map (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.proj (R := ℂ) (φ := U) i)

def together (p : ∀ i, CompletedTensor E (U i) →L[ℂ] X i) :=
  ContinuousLinearMap.pi (fun i ↦ (p i).comp (component i))

omit [Fintype ι] in
theorem together_apply (z : CompletedTensor E (∀ i, U i)) (i : ι) :
    together p z i = p i (component i z) := rfl

variable (T : ∀ i, IntegralTests dg A (B i) (a i) (p i))

include T in
theorem open_quotient : IsOpenQuotientMap (together p) := by
  obtain ⟨d,hd⟩ := tensor_pi (E := E) (U := U) (ContinuousLinearEquiv.refl ℂ (∀ i, U i))
  have he : together p = (ContinuousLinearMap.piMap p).comp d.toContinuousLinearMap := by
    ext z i
    exact congrArg (p i) (hd z i).symm
  rw [he]
  exact (IsOpenQuotientMap.piMap fun i ↦ ⟨(T i).onto,(p i).continuous,(T i).opened⟩).comp
    d.toHomeomorph.isOpenQuotientMap

def joined :
    IntegralTests dg A (sumPair B) (piAct a) (together p) where
  onto := (open_quotient T).surjective
  opened := (open_quotient T).isOpenMap
  entry z y v := ∑ i, (T i).entry (component i z) y (v i)
  first y v := by
    choose L h using fun i ↦ (T i).first y (v i)
    refine ⟨∑ i, (L i).comp (component i),fun z ↦ ?_⟩
    simp [h]
  last z y := by
    choose L h using fun i ↦ (T i).last (component i z) y
    refine ⟨∑ i, (L i).comp (ContinuousLinearMap.proj i),fun v ↦ ?_⟩
    simp [h]
  zero z := by
    classical
    constructor
    · intro h y v
      exact Finset.sum_eq_zero fun i _ ↦ ((T i).zero _).mp (congrFun h i) y (v i)
    · intro h
      ext i
      apply ((T i).zero (component i z)).mpr
      intro y v
      specialize h y (Pi.single i v)
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ he
        obtain ⟨L,hL⟩ := (T j).last (component j z) y
        rw [hL,Pi.single_eq_of_ne he,map_zero]
      · simp
  absolute x u y v := by
    simp only [sumPair_apply,Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ ↦ (T i).absolute x (u i) y (v i)
  pure x u y v := by
    simp only [sumPair_apply,Finset.mul_sum]
    have hint (i) (_ : i ∈ Finset.univ) : Integrable (fun g ↦ A g x y * B i (piAct a g u i) (v i)) dg :=
      (T i).absolute x (u i) y (v i)
    rw [integral_finsetSum _ hint]
    apply Finset.sum_congr rfl
    intro i _
    rw [component,CompletedTensor.map_pure,(T i).pure]
    rfl

end IntegralTests
end BMSZ.Analysis.StarExact
