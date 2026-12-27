import CombUnipotent.Cartans.RealParameterWall
import CombUnipotent.Cartans.RealMatrixPacketTriangular

/-! # The basal subrepresentation in Counting Lemma 4.8 -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Cartans

variable {R G J I K V W : Type} [Ring R] [Algebra ℂ R] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def basal (b : Basis I ℂ V) (S : Set I) : Submodule ℂ V := Submodule.span ℂ (b '' S)

theorem in_basal (b : Basis I ℂ V) (S : Set I) (x : V) :
    x ∈ basal b S ↔ ∀ i, b.repr x i ≠ 0 → i ∈ S := by
  rw [basal,b.mem_span_image]
  exact ⟨fun h i hi ↦ h (Finsupp.mem_support_iff.mpr hi),
    fun h i hi ↦ h i (Finsupp.mem_support_iff.mp hi)⟩

theorem basic (b : Basis I ℂ V) {S : Set I} {i : I} (hi : i ∈ S) : b i ∈ basal b S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem basis_stable {b : Basis I ℂ V} {S : Set I} {u : V →ₗ[ℂ] V}
    (h : ∀ i ∈ S, ∀ j, b.repr (u (b i)) j ≠ 0 → j ∈ S) :
    ∀ x ∈ basal b S, u x ∈ basal b S := by
  intro x hx
  change x ∈ Submodule.span ℂ (b '' S) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact (in_basal b S _).mpr (h i hi)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

/-- In the application J indexes the simple roots in the integral subsystem.
Each generator may use a different regular point and singular translate. -/
structure System (R : Type) [Ring R] [Algebra ℂ R] (r : J → G)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (a : I → K) (b : Basis I ℂ V) (c : Basis K ℂ W) where
  generates : Subgroup.closure (Set.range r) = ⊤
  walls : ∀ j, AtWall R a b c (ρ (r j)) (τ (r j))

variable {r : J → G} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}

namespace System

variable [Finite G] (D : System R r ρ τ a b c)

def Closed (S : Set K) : Prop := ∀ j, (D.walls j).Closed S

theorem lemma_4_8 {S : Set K} (h : D.Closed S) (g : G) :
    ∀ x ∈ basal b (a ⁻¹' S), ρ g x ∈ basal b (a ⁻¹' S) := by
  refine OrbitTable.generators_induction D.generates
    (fun u ↦ ∀ x ∈ basal b (a ⁻¹' S), ρ u x ∈ basal b (a ⁻¹' S)) ?_ ?_ ?_ g
  · rintro _ ⟨j,rfl⟩
    exact basis_stable fun _ hi _ he ↦ (D.walls j).closed (h j) hi he
  · intro x hx
    rw [map_one]
    exact hx
  · intro g k hg hk x hx
    rw [map_mul]
    exact hg _ (hk x hx)

theorem coefficient {S : Set K} (h : D.Closed S) (g : G) {i j : I} (hi : a i ∈ S)
    (he : b.repr (ρ g (b i)) j ≠ 0) : a j ∈ S :=
  (in_basal _ _ _).mp (D.lemma_4_8 h g _ (basic b hi)) j he

end System

end BMSZ.Counting.Continuation.Wall
