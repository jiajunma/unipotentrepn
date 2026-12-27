import CombUnipotent.Analysis.SchwartzAction
import CombUnipotent.Analysis.BalancedVacuumGeometry

/-! # A character on any covering is determined by its restriction over the compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {G H : Type*} [Group G] [Group H]

def Determines (K : Subgroup G) :=
  ∀ (χ : G →* ℂ), (∀ k ∈ K, χ k = 1) → ∀ g, χ g = 1

theorem Determines.prod {K : Subgroup G} {J : Subgroup H} (hk : Determines K)
    (hj : Determines J) : Determines (K.prod J) := by
  intro χ h g
  have h₁ := hk (χ.comp (MonoidHom.inl G H)) (fun k ℓ ↦ h _ ⟨ℓ,J.one_mem⟩) g.1
  have h₂ := hj (χ.comp (MonoidHom.inr G H)) (fun k ℓ ↦ h _ ⟨K.one_mem,ℓ⟩) g.2
  rw [show g = (g.1,1)*(1,g.2) by simp,map_mul]
  exact (congrArg₂ (· * ·) h₁ h₂).trans (mul_one _)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V}

def compact (π : G →* C.realGroup) : Subgroup G :=
  C.compactGroup.comap (C.realGroup.subtype.comp π)

theorem determines_of_surjective (π : G →* C.realGroup) (hs : Function.Surjective π) :
    Determines (compact π) := by
  intro χ h g
  obtain ⟨k,b,hk,hg,_,hi,hd,_⟩ := C.polar_decomposition (π g)
  obtain ⟨D⟩ := hd 1
  obtain ⟨c,hc⟩ := hs (D.power (1/2))
  obtain ⟨l,hl⟩ := hs C.inverter
  have hx : g * (c*c)⁻¹ ∈ compact π := by
    change (π _).val ∈ C.compactGroup
    rw [map_mul,map_inv,map_mul,hc,D.power_square,hg,mul_inv_cancel_right]
    exact hk
  have hy : l*c*l⁻¹*c ∈ compact π := by
    change (π _).val ∈ C.compactGroup
    rw [map_mul,map_mul,map_mul,map_inv,hc,hl,D.power_conj (hi 1),inv_mul_cancel]
    exact C.compactGroup.one_mem
  have he : χ (l*c*l⁻¹*c) = χ (c*c) := by
    rw [map_mul,map_mul,map_mul,map_mul,mul_right_comm (χ l) (χ c),← map_mul,
      mul_inv_cancel,map_one,one_mul]
  rw [← inv_mul_cancel_right g (c*c),map_mul,h _ hx,one_mul,← he]
  exact h _ hy

end BMSZ.Analysis.Heisenberg.Kernel
