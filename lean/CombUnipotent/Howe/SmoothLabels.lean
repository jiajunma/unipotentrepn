import CombUnipotent.Howe.SmoothImages

/-!
# Small labels for all isomorphism classes on a fixed cover

The label records all topologies obtained from finite separating
families on this representation. Both the space and all its scalar
tests may vary. The label type depends only on the group.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

variable {E F V : Type} [TopologicalSpace E] [TopologicalSpace F]

theorem images_comp (f : F → V) (u : E ≃ₜ F) : images (f ∘ u) = images f := by
  ext U
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨u '' W,u.isOpenMap W hW,Set.image_image f u W⟩
  · rintro ⟨W,hW,rfl⟩
    exact ⟨u ⁻¹' W,u.continuous.isOpen_preimage W hW,by
      exact (Set.image_image f u _).symm.trans (by rw [Set.image_preimage_eq _ u.surjective])⟩

abbrev Label (G : Type) : Type := ∀ n : ℕ, Set (Set (Set (Fin n → G → ℂ)))

variable {G : Type} [Group G] {X Y : Action G}

def label (X : Action G) : Label G :=
  fun n ↦ {T | ∃ L : Fin n → X.V →L[ℂ] ℂ,
    Function.Injective (samples X L) ∧ images (samples X L) = T}

theorem label_le (m : Action.Match X Y) (n : ℕ) : label Y n ⊆ label X n := by
  rintro _ ⟨K,hk,rfl⟩
  let L := fun i ↦ (K i).comp (equivalence m).toContinuousLinearMap
  have hh : (samples X L : X.V → _) = samples Y K ∘ (equivalence m).toHomeomorph := by
    funext x i g
    change K i (equivalence m (X.act g x)) = K i (Y.act g (equivalence m x))
    rw [intertwines]
  exact ⟨L,hh.symm ▸ hk.comp (equivalence m).injective,
    by rw [hh]; exact images_comp _ _⟩

theorem label_eq (m : Action.Match X Y) : label X = label Y :=
  funext fun n ↦ Set.Subset.antisymm (label_le (TypeAPacket.inverse m) n) (label_le m n)

theorem label_iff {S : ClassicalGroup} {d : S.CoverData}
    {A B : Action S.G} (a : CasselmanWallach d (operators A)) :
    label A = label B ↔ Nonempty (Action.Match A B) := by
  refine ⟨fun e ↦ ?_,fun ⟨m⟩ ↦ label_eq m⟩
  obtain ⟨n,L,hL⟩ := finite_tests a
  have h : images (samples A L) ∈ label B n := by rw [← e]; exact ⟨L,hL,rfl⟩
  obtain ⟨K,hK,h⟩ := h
  exact match_of_images hL hK h.symm

end BMSZ.Howe.SmoothTower
