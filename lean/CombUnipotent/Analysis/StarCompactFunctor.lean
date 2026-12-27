import CombUnipotent.Analysis.StarCompactTests

/-! # Injectivity on star quotients without a map on the smooth duals -/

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

namespace IntegralTests
open CompletedTensor
variable (I : IntegralTests dg A B a p) (J : IntegralTests dg A C b q)
  (ht : Exhausts f B C) (hf : ∀ g u, f (a g u) = b g (f u))

include hf in
theorem entry_eq {v z} (h : Match f B C v z) (x : CompletedTensor E U) (y : F) :
    I.entry x y v = J.entry (map (ContinuousLinearMap.id ℂ E) f x) y z := by
  obtain ⟨L,hL⟩ := I.first y v
  obtain ⟨M,hM⟩ := J.first y z
  have he : L = M.comp (map (ContinuousLinearMap.id ℂ E) f) := by
    apply CompletedTensor.ext
    intro r u
    rw [← hL,ContinuousLinearMap.comp_apply,← hM,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,
      I.pure,J.pure]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by dsimp only; rw [h, hf])
  rw [hL,hM,he]
  rfl

include I J ht hf in
theorem radical (x : CompletedTensor E U) :
    p x = 0 ↔ q (map (ContinuousLinearMap.id ℂ E) f x) = 0 := by
  rw [I.zero,J.zero]
  constructor
  · intro he y z
    obtain ⟨L,hL⟩ := J.last (map (ContinuousLinearMap.id ℂ E) f x) y
    rw [hL]
    apply ht.last L _ z
    intro v w h
    rw [← hL,← entry_eq I J hf h,he]
  · intro he y v
    obtain ⟨L,hL⟩ := I.last x y
    rw [hL]
    apply ht.first L _ v
    intro t z h
    rw [← hL,entry_eq I J hf h,he]

include I J ht hf in
theorem inject :
    ∃ d : X →L[ℂ] Y, Function.Injective d ∧ ∀ x, d (p x) = q (map (ContinuousLinearMap.id ℂ E) f x) := by
  let u := q.comp (map (ContinuousLinearMap.id ℂ E) f)
  have h : p.toLinearMap.ker ≤ u.toLinearMap.ker := fun x ↦ (radical I J ht hf x).mp
  let e := p.toLinearMap.quotKerEquivOfSurjective I.onto
  let F := (p.ker.liftQ u.toLinearMap h).comp e.symm.toLinearMap
  have he (x) : F (p x) = u x := by
    change (p.ker.liftQ u.toLinearMap h) (e.symm (p x)) = _
    exact congrArg _ (LinearMap.quotKerEquivOfSurjective_symm_apply p.toLinearMap I.onto x)
  have hc : Continuous F := by
    rw [(I.opened.isQuotientMap p.continuous I.onto).continuous_iff,show F ∘ p = u from funext he]
    exact u.continuous
  refine ⟨⟨F,hc⟩,?_,he⟩
  apply (injective_iff_map_eq_zero F).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := I.onto z
  rw [he] at hz
  exact (radical I J ht hf x).mpr hz

variable {D : Type*}

def Tracks (p : CompletedTensor E U →L[ℂ] X)
    (s : D → U →L[ℂ] U) (t : D → X →L[ℂ] X) :=
  ∀ k z, p (map (ContinuousLinearMap.id ℂ E) (s k) z) = t k (p z)

variable {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

theorem intertwines (hp : Function.Surjective p)
    (hs : Tracks p s t) (hs' : Tracks q s' t') (he : ∀ k u, f (s k u) = s' k (f u))
    {d : X →L[ℂ] Y} (hd : ∀ x, d (p x) = q (map (ContinuousLinearMap.id ℂ E) f x)) :
    ∀ k x, d (t k x) = t' k (d x) := by
  intro k z
  obtain ⟨x,rfl⟩ := hp z
  rw [← hs,hd,hd,← hs']
  congr 1
  let idE := ContinuousLinearMap.id ℂ E
  have h : (map idE f).comp (map idE (s k)) = (map idE (s' k)).comp (map idE f) := by
    apply CompletedTensor.ext
    intro x v
    simp [he]
  exact DFunLike.congr_fun h x

include I J ht hf in
theorem injection (hs : Tracks p s t) (hs' : Tracks q s' t') (he : ∀ k u, f (s k u) = s' k (f u)) :
    ∃ d : X →L[ℂ] Y, Function.Injective d ∧
      (∀ x, d (p x) = q (map (ContinuousLinearMap.id ℂ E) f x)) ∧
      ∀ k x, d (t k x) = t' k (d x) := by
  obtain ⟨d,hi,hd⟩ := inject I J ht hf
  exact ⟨d,hi,hd,intertwines I.onto hs hs' he hd⟩

end IntegralTests
end BMSZ.Analysis.StarExact
