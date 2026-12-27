import CombUnipotent.Analysis.OpenCellCompactFlag

/-! # The ambiguity of the compact representatives of a flag -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic ι η κ}
variable {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
  {I V Y₀ : Type*} [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {P : Bundle pr I V} {θ : S → ℂ}

/-- The two stabilizer inclusions and the compatibility of the two
compact subgroups with the middle Levi block. -/
structure Stabilizers (Y : Gram.Witt Q A B Z)
    (i₁ : L →* G) (j₁ : L →* X) : Prop where
  flag : ∀ h, (∀ z, ∃ w, B h (Y.l z) = Y.l w) → h ∈ Q.P
  compact : ∀ g, (∃ R : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = R u) → ∃ l, i₁ l = g
  inclusion : ∀ l, ι (i₁ l) = κ (j₁ l)

theorem flags [TopologicalSpace H] {Y : Gram.Witt Q A B Z}
    (h : Stabilizers Y i₁ j₁) (C : Cosets P η θ)
    {x y : X} (hx : flag Y (κ x) = flag Y (κ y)) :
    ∃ l s k, η s = κ k ∧ κ x = η s⁻¹ * (ι (i₁ l)⁻¹ * κ y) := by
  obtain ⟨g,r,hr,n,hn,he⟩ := Q.levi _ (h.flag _ (flag_stable Y hx))
  obtain ⟨s,hs⟩ := (Q.subgroup _).mpr ⟨r,hr,n,hn,rfl⟩
  obtain ⟨t,ht⟩ := Q.normalize g s
  have he' : κ (x*y⁻¹) = η t * ι g := by
    rw [map_mul,map_inv,he,mul_assoc,hs,ht]
  have e : pr (ι (g⁻¹)⁻¹) = pr (κ (x*y⁻¹)) := by
    rw [inv_inv,he',C.left]
  obtain ⟨l,hl⟩ := h.compact g⁻¹ (C.stabilizer Y.blocks Q.normalize
    (Gram.short_adjoint Y.j) (fun u ↦ (Y.j.norm_map u).le) Y.compact e)
  refine ⟨l,t⁻¹,(x*y⁻¹*j₁ l)⁻¹,?_,?_⟩
  · rw [map_inv,map_inv,map_mul,he',← h.inclusion,hl,mul_assoc,← map_mul,
      mul_inv_cancel,map_one,mul_one]
  · rw [inv_inv,hl,inv_inv,← mul_assoc,← he',map_mul,map_inv,inv_mul_cancel_right]
end Compact
end BMSZ.Analysis.OpenCell
