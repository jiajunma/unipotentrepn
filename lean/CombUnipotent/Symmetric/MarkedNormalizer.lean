import CombUnipotent.Symmetric.MarkedGroupTransport
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The real Weyl group as a quotient of the actual normalizer -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module Subgroup

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Group G]

abbrev RealWeyl (H : Subgroup G) := (Subgroup.normalizer (H : Set G)) ⧸ (H.subgroupOf (Subgroup.normalizer (H : Set G)))

variable {B : Basis (Fin n) ℂ V} {ρ : G →* V ≃ₗ[ℂ] V}

namespace Separates

variable (h : Separates B ρ)

include h in
theorem normalizes_iff (g : G) :
    g ∈ Subgroup.normalizer (lineGroup B ρ : Set G) ↔ ∃! σ : S n, Carries B B σ (ρ g) :=
  (Subgroup.mem_normalizer_iff).trans (conjugate_iff_carries h B g)

def permutation (g : Subgroup.normalizer (lineGroup B ρ : Set G)) : S n :=
  ((h.normalizes_iff g.val).mp g.property).exists.choose

theorem carries (g : Subgroup.normalizer (lineGroup B ρ : Set G)) :
    Carries B B (h.permutation g) (ρ g.val) :=
  ((h.normalizes_iff g.val).mp g.property).exists.choose_spec

def normalizerAction : Subgroup.normalizer (lineGroup B ρ : Set G) →* S n where
  toFun := h.permutation
  map_one' := by
    apply (h.carries 1).unique
    rw [Subgroup.coe_one, map_one]
    exact Carries.one B
  map_mul' g k := by
    apply (h.carries (g * k)).unique
    rw [Subgroup.coe_mul, map_mul]
    exact (h.carries g).mul (h.carries k)

theorem action_eq (g : Subgroup.normalizer (lineGroup B ρ : Set G)) (σ : S n) :
    h.normalizerAction g = σ ↔ Carries B B σ (ρ g.val) := by
  constructor
  · rintro rfl
    exact h.carries g
  · exact fun hg ↦ (h.carries g).unique hg

theorem kernel : h.normalizerAction.ker =
    (lineGroup B ρ).subgroupOf (Subgroup.normalizer (lineGroup B ρ : Set G)) := by
  ext g
  exact (h.action_eq g 1).trans (carries_one_iff B ρ g.val)

theorem image_iff (σ : S n) :
    σ ∈ h.normalizerAction.range ↔ ∃ g : G, Carries B B σ (ρ g) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.val, (h.action_eq g σ).mp hg⟩
  · rintro ⟨g, hg⟩
    have hn : g ∈ Subgroup.normalizer (lineGroup B ρ : Set G) := Subgroup.mem_normalizer_iff.mpr hg.conjugates
    exact ⟨⟨g, hn⟩, (h.action_eq _ σ).mpr hg⟩

def quotientEquiv {W : Subgroup (S n)} (he : h.normalizerAction.range = W) :
    RealWeyl (lineGroup B ρ) ≃* W :=
  (QuotientGroup.quotientMulEquivOfEq h.kernel.symm).trans
    ((QuotientGroup.quotientKerEquivRange h.normalizerAction).trans
      (MulEquiv.subgroupCongr he))

theorem quotient_carries {W : Subgroup (S n)} (he : h.normalizerAction.range = W)
    (g : Subgroup.normalizer (lineGroup B ρ : Set G)) :
    Carries B B (h.quotientEquiv he (QuotientGroup.mk g)).val (ρ g.val) :=
  h.carries g

end Separates

end BMSZ.Counting.Symmetric.Marked.Frame
