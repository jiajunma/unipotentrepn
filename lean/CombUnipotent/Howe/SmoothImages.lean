import CombUnipotent.Howe.SmoothTests

/-!
# Recovering a Fréchet representation from its scalar tests

A continuous injection into a product of scalar spaces need not induce
the original topology. Retain the images of all open sets. They recover
both the range and the topology on the range.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

variable {E F V : Type} [TopologicalSpace E] [TopologicalSpace F]

def images (f : E → V) : Set (Set V) := Set.image f '' {U | IsOpen U}

variable {f : E → V} {g : F → V}

theorem range_le (h : images f = images g) : Set.range f ⊆ Set.range g := by
  have hm : f '' Set.univ ∈ images g := h ▸ (show f '' Set.univ ∈ images f from
    ⟨_,isOpen_univ,rfl⟩)
  obtain ⟨U,_,he⟩ := hm
  rw [← Set.image_univ,← he]
  exact Set.image_subset_range g U

theorem continuous_of_images (hf : Function.Injective f) (hg : Function.Injective g)
    (h : images f = images g) {u : E → F} (hu : ∀ x, g (u x) = f x) : Continuous u := by
  apply continuous_def.mpr
  intro U hU
  have hm : g '' U ∈ images f := h.symm ▸ (show g '' U ∈ images g from ⟨_,hU,rfl⟩)
  obtain ⟨W,hW,e⟩ := hm
  have hw : W = u ⁻¹' U := by
    ext x
    constructor
    · intro hx
      have hx' : f x ∈ g '' U := e ▸ Set.mem_image_of_mem f hx
      obtain ⟨y,hy,he⟩ := hx'
      change u x ∈ U
      exact (hg (he.trans (hu x).symm)) ▸ hy
    · intro hx
      have hx' : f x ∈ f '' W := by rw [e,← hu]; exact Set.mem_image_of_mem g hx
      obtain ⟨y,hy,he⟩ := hx'
      exact hf he ▸ hy
  exact hw ▸ (show IsOpen W from hW)

variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V]

theorem equiv_of_images {a : E →ₗ[ℂ] V} {b : F →ₗ[ℂ] V}
    (ha : Function.Injective a) (hb : Function.Injective b) (h : images a = images b) :
    ∃ e : E ≃L[ℂ] F, ∀ x, b (e x) = a x := by
  have he : LinearMap.range a = LinearMap.range b :=
    le_antisymm (range_le h) (range_le h.symm)
  let e := (LinearEquiv.ofInjective a ha).trans
    ((LinearEquiv.ofEq _ _ he).trans (LinearEquiv.ofInjective b hb).symm)
  have hu (x : E) : b (e x) = a x := by
    simp [e]
  have hv (y : F) : a (e.symm y) = b y := by rw [← hu,e.apply_symm_apply]
  exact ⟨⟨e,continuous_of_images ha hb h hu,continuous_of_images hb ha h.symm hv⟩,hu⟩

variable {G : Type} [Group G] {X Y : Action G} {n : ℕ}
  {L : Fin n → X.V →L[ℂ] ℂ} {K : Fin n → Y.V →L[ℂ] ℂ}

theorem match_of_images (hx : Function.Injective (samples X L))
    (hy : Function.Injective (samples Y K)) (h : images (samples X L) = images (samples Y K)) :
    Nonempty (Action.Match X Y) := by
  obtain ⟨e,he⟩ := equiv_of_images hx hy h
  refine ⟨matchOfEquiv e (fun g x ↦ hy ?_)⟩
  funext i k
  rw [he,samples_act,samples_act,he]

end BMSZ.Howe.SmoothTower
