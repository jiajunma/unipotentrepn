import CombUnipotent.Specht.Outer
import CombUnipotent.CountingProof.SignedPerm

/-! # Restriction to the kernel of a quadratic character, in actual Hom dimensions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

variable {G K : Type} [Group G] [Group K]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (H : Subgroup G) (χ : G →* ℂ)

structure Cut : Prop where
  sq : ∀ g, χ g * χ g = 1
  mem : ∀ g, g ∈ H ↔ χ g = 1
  odd : ∃ g, χ g = -1

variable {H χ}

theorem Cut.dichotomy (h : Cut H χ) (g) : χ g = 1 ∨ χ g = -1 :=
  mul_self_eq_one_iff.mp (h.sq g)

theorem Cut.two (h : Cut H χ) : H.index = 2 := by
  obtain ⟨a,ha⟩ := h.odd
  refine Subgroup.index_eq_two_iff.mpr ⟨a,fun g ↦ ?_⟩
  rcases h.dichotomy g with he|he <;> norm_num [h.mem,map_mul,he,ha,Xor]

theorem Cut.total [Fintype G] [Fintype H] (h : Cut H χ) (f : G → ℂ) :
    (∑ g, f g) + (∑ g, χ g * f g) = 2 * ∑ g : H, f g.val := by
  have he : ∑ g : G, (if g ∈ H then f g else 0) = ∑ g : H, f g.val := by
    rw [← sum_filter]
    refine sum_bij (fun g hg ↦ ⟨g,(mem_filter.mp hg).2⟩) (by simp)
      (fun _ _ _ _ e ↦ congrArg Subtype.val e) ?_ (fun _ _ ↦ rfl)
    exact fun g _ ↦ ⟨g.val,mem_filter.mpr ⟨mem_univ _,g.prop⟩,rfl⟩
  rw [← he,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro g _
  rcases h.dichotomy g with h₁|h₁ <;> norm_num [h.mem,h₁,two_mul]

theorem Cut.averages [Fintype G] [Fintype H] (h : Cut H χ) (f : G → ℂ) :
    average H (fun g ↦ f g.val) = average G f + average G (fun g ↦ χ g * f g) := by
  unfold average
  rw [← mul_add,h.total,← H.index_mul_card,h.two,Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev,
    mul_assoc,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]

def twist (χ : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by ext v; simp [map_mul,smul_smul,mul_comm]

theorem char_twist (χ : G →* ℂ) (ρ : Representation ℂ G V) (g : G) :
    (twist χ ρ).character g = χ g * ρ.character g :=
  map_smul (LinearMap.trace ℂ V) (χ g) (ρ g)

variable [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Cut.hom (h : Cut H χ) (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    finrank ℂ (IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) =
      finrank ℂ (ρ.IntertwiningMap σ) + finrank ℂ (ρ.IntertwiningMap (twist χ σ)) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,hom_avg,hom_avg,hom_avg]
  simp only [char_twist,mul_assoc]
  exact h.averages (fun g ↦ σ.character g * ρ.character g⁻¹)

def restricted (H : Subgroup G) (φ : K →* G) (ψ : K →* ℂ) (σ : Representation ℂ G V) :=
  finrank ℂ (IntertwiningMap ((ind φ (characterLine ψ)).comp H.subtype) (σ.comp H.subtype))

omit [Finite G] [FiniteDimensional ℂ V] in
theorem ind_hom (φ : K →* G) (ψ : K →* ℂ) (σ : Representation ℂ G V) :
    finrank ℂ ((ind φ (characterLine ψ)).IntertwiningMap σ) = inducedMultiplicity φ ψ σ :=
  (Rep.homLinearEquiv (Rep.ind φ (Rep.of (characterLine ψ))) (Rep.of σ)).finrank_eq.symm

theorem Cut.restriction (h : Cut H χ) (φ : K →* G) (ψ : K →* ℂ)
    (σ : Representation ℂ G V) :
    restricted H φ ψ σ =
    inducedMultiplicity φ ψ σ + inducedMultiplicity φ ψ (twist χ σ) := by
  rw [restricted,h.hom,ind_hom,ind_hom]

open SignedPerm
theorem signed_cut (I : Type) [Fintype I] [Nonempty I] :
    Cut (even I) parity :=
  ⟨parity_sq,fun _ ↦ mem_even,⟨SignedPerm.flip (Classical.arbitrary I),parity_flip _⟩⟩

end BMSZ.Counting.Wreath
