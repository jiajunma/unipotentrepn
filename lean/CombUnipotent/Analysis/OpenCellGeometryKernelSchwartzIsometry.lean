import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzOrbit

/-! # Compact ambiguity of a lifted flag and the transformation of fixed sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H]
  [Group S] [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
variable {G X : Type*} [Group G] [Group X] {ι : G →* H} {κ : X →* H}
  {U D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)}

theorem Cosets.stabilizer (Q : Cosets P η θ) (P₀ : Blocks A B ι η)
    (hn : ∀ g s, ∃ t, ι g * η s = η t * ι g)
    (hp : ∀ z, ‖P₀.p z‖ ≤ ‖z‖) (hj : ∀ u, ‖P₀.j u‖ ≤ ‖u‖)
    (hk : ∀ k z, ‖B (κ k) z‖ ≤ ‖z‖)
    {g k} (h : pr (ι g⁻¹) = pr (κ k)) :
    ∃ L : U ≃ₗᵢ[ℝ] U, ∀ u, A g u = L u := by
  have h₀ (l : X) (z : D) : ‖B (κ l)⁻¹ z‖ ≤ ‖z‖ := by rw [← map_inv κ]; exact hk _ _
  apply P₀.isometry (P₀.short hp hj (h₀ k) ((Q.quotient _ _).mp h))
  apply P₀.short hp hj (h₀ k⁻¹)
  obtain ⟨s,hs⟩ := (Q.quotient _ _).mp h
  obtain ⟨t,ht⟩ := hn g s
  have he : 1 = η t * (ι g * κ k) := by
    rw [← mul_assoc,← ht,mul_assoc,← hs,← map_mul,mul_inv_cancel,map_one]
  rw [inv_inv]
  apply (Q.quotient _ _).mp
  have eq : κ k⁻¹ = η t * ι g := by
    rw [map_inv κ]
    exact (inv_eq_of_mul_eq_one_left (by rw [mul_assoc]; exact he.symm)).trans rfl
  rw [eq,Q.left]

theorem Cosets.transition (Q : Cosets P η θ)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (w : H → E)
    (h : ∀ s y, θ s • w (η s⁻¹ * y) = w y)
    (x y : H) (he : pr x = pr y) : w x = P.C x y • w y := by
  obtain ⟨s,rfl⟩ := (Q.quotient _ _).mp he
  have ht : θ s⁻¹ * P.C (η s * y) y = 1 := by simpa only [inv_inv] using Q.normalized s⁻¹ y
  have hw : θ s⁻¹ • w (η s * y) = w y := by simpa only [inv_inv] using h s⁻¹ y
  calc w (η s * y) = (θ s⁻¹ * P.C (η s * y) y) • w (η s * y) := by rw [ht,one_smul]
       _ = _ := by rw [mul_comm,mul_smul,hw]

end Packing
end BMSZ.Analysis.OpenCell.Induction
