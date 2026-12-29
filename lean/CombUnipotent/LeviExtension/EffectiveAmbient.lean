import CombUnipotent.LeviExtension.EffectiveRegular

/-! # The ambient module of regular functions with arbitrary vector values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Submodule
variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
  [Module S U] [IsScalarTower ℂ S U] (A : Subalgebra ℂ (G → ℂ)) (T : Subalgebra ℂ (G → S))

/-- Regular functions with values in a complex vector space.
Each function takes values in a finite dimensional subspace. -/
def regular (A : Subalgebra ℂ (G → ℂ)) (U : Type) [AddCommGroup U] [Module ℂ U] :=
  span A (Set.range (Function.const G : U → G → U))

theorem promote_smul (b : G → ℂ) (y : G → U) :
    promote G S b • y = b • y := by
  funext g
  exact IsScalarTower.algebraMap_smul S (b g) (y g)

theorem regular_subset {L : Submodule (combined A T) (G → U)}
    (h : ∀ u, Function.const G u ∈ L) {x : G → U} (hx : x ∈ regular A U) : x ∈ L := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact h u
  | zero => exact L.zero_mem
  | add _ _ _ _ hx hy => exact L.add_mem hx hy
  | smul b y _ hy =>
    change b.val • y ∈ L
    rw [← promote_smul (S := S)]
    exact L.smul_mem (⟨_,regular_mem A T b.property⟩ : combined A T) hy

omit [Module ℂ U] [IsScalarTower ℂ S U] in
theorem constants_fg (B : Subalgebra ℂ (G → S)) (hc : ∀ a, Function.const G a ∈ B)
    [Module.Finite S U] :
    (span B (Set.range (Function.const G : U → G → U))).FG := by
  classical
  obtain ⟨t,ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule S U).FG)
  let L := span B (↑(t.image (Function.const G)) : Set (G → U))
  refine ⟨t.image (Function.const G),le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
    exact subset_span (Set.mem_range_self _)
  · rintro _ ⟨u,rfl⟩
    have hu : u ∈ span S (↑t : Set U) := by rw [ht]; exact mem_top
    change Function.const G u ∈ L
    induction hu using Submodule.span_induction with
    | mem x hx => exact subset_span (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    | zero => exact L.zero_mem
    | add _ _ _ _ hx hy => exact L.add_mem hx hy
    | smul a u _ hu => exact L.smul_mem (⟨_,hc a⟩ : B) hu

end BMSZ.Theory.LeviExtension.Effective
