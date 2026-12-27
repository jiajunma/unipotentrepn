import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzProjection

/-! # Construction of the commuting actions from the covering charts -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group X] [TopologicalSpace X] {ι : G →* H} {κ : X →* H}

theorem Cosets.orbit (Q : Cosets P η θ) (hp : Continuous pr)
    (hi : Continuous ι) (hk : Continuous κ)
    (hn : ∀ g s, ∃ t, ι g * η s = η t * ι g)
    (hl : ∀ i z, ∃ g k, pr (P.lift i z) = pr (ι g⁻¹ * κ k)) :
    ∃ (a : G → Y₀ → Y₀) (O : Orbit a X), O.o = pr 1 ∧
      (∀ g y, pr (ι g⁻¹ * y) = a g (pr y)) ∧
      (∀ k y, pr (y * κ k) = O.b k (pr y)) := by
  obtain ⟨a,ha,hL⟩ := Q.descend hp (fun g y ↦ ι g⁻¹ * y)
    ((hi.comp continuous_fst.inv).mul continuous_snd) (by
      intro g s y
      obtain ⟨t,ht⟩ := hn g⁻¹ s
      rw [← mul_assoc,ht,mul_assoc,Q.left])
  obtain ⟨b,hb,hR⟩ := Q.descend hp (fun k y ↦ y * κ k)
    (continuous_snd.mul (hk.comp continuous_fst)) (by
      intro k s y
      rw [mul_assoc,Q.left])
  refine ⟨a,⟨pr 1,b,ha,hb,?_,?_,?_,?_,?_,?_⟩,rfl,hL,hR⟩
  · intro y
    obtain ⟨x,rfl⟩ := projection_surjective P y
    rw [← hL,inv_one,map_one,one_mul]
  · intro y
    obtain ⟨x,rfl⟩ := projection_surjective P y
    rw [← hR,map_one,mul_one]
  · intro g h y
    obtain ⟨x,rfl⟩ := projection_surjective P y
    rw [← hL,← hL,← hL,mul_inv_rev,map_mul,mul_assoc]
  · intro k l y
    obtain ⟨x,rfl⟩ := projection_surjective P y
    rw [← hR,← hR,← hR,map_mul,mul_assoc]
  · intro g k y
    obtain ⟨x,rfl⟩ := projection_surjective P y
    rw [← hL,← hR,← hR,← hL,mul_assoc]
  · intro y
    obtain ⟨i,h⟩ := P.cover y
    obtain ⟨g,k,he⟩ := hl i (P.z i y)
    exact ⟨g,k,by rw [← hR,one_mul,← hL,← he,P.target _ _ h]⟩

end Packing
end BMSZ.Analysis.OpenCell.Induction
