import CombUnipotent.Analysis.IntegralFibreReductive

/-!
# Fibre ranks for the two ordinary lifts in Proposition 10.5

Use the same submodule of differences as the geometric fibre (4.18).
The action below includes the fixed vacuum character. It can be defined
on a covering group. Only the action after descent needs to factor through
the order-two determinant quotient. No multiplicity-one condition is used.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Bundle
open Module

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {ρ : G →* Module.End ℂ E} {δ : G →* ℂ} {a : G}

/-- Twisting an arbitrary fibre by the determinant of the source. -/
def twist (ρ : G →* Module.End ℂ E) (δ : G →* ℂ) : G →* Module.End ℂ E where
  toFun g := δ g • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext x
    simp only [map_mul, mul_apply_eq_comp, LinearMap.smul_apply, map_smul, mul_smul]
    exact smul_comm _ _ _

theorem twist_apply (g : G) (x : E) : twist ρ δ g x = δ g • ρ g x := rfl

/-- With no complementary space, only the kernel of the cover can remain. -/
def trivialEquiv (h : ∀ g, ρ g = 1) : (E ⧸ moving ρ) ≃ₗ[ℂ] E :=
  Submodule.quotEquivOfEqBot _ (by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,_,rfl⟩
    rw [h, one_apply_eq_self, sub_self]
    exact Submodule.zero_mem _)

/-- The double cover is allowed to be nontrivial. The normalized action
kills the kernel of an onto sign character. -/
structure Reflects (ρ : G →* Module.End ℂ E) (δ : G →* ℂ) : Prop where
  signs : ∀ g, δ g = 1 ∨ δ g = -1
  negative : ∃ g, δ g = -1
  descends : ∀ g, δ g = 1 → ρ g = 1

namespace Reflects

variable (r : Reflects ρ δ)

include r

theorem twisted : Reflects (twist ρ δ) δ := by
  refine ⟨r.signs, r.negative, fun g hg ↦ ?_⟩
  change δ g • ρ g = 1
  rw [hg, one_smul, r.descends g hg]

theorem square (ha : δ a = -1) (x : E) : ρ a (ρ a x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, r.descends _ (by rw [map_mul, ha]; simp)]
  rfl

theorem negative_action (ha : δ a = -1) {g : G} (hg : δ g = -1) :
    ρ g = ρ a := by
  have h := r.descends (g*a) (by rw [map_mul,hg,ha]; simp)
  rw [map_mul] at h
  ext x
  calc
    ρ g x = ρ g (ρ a (ρ a x)) := by rw [r.square ha]
    _ = ρ a x := by rw [← mul_apply_eq_comp, h]; rfl

theorem fixed_iff (ha : δ a = -1) (x : E) : x ∈ fixed ρ ↔ ρ a x = x := by
  refine ⟨fun hx ↦ hx a, fun hx g ↦ ?_⟩
  rcases r.signs g with h|h
  · rw [r.descends _ h]; rfl
  · rw [r.negative_action ha h, hx]

/-- The invariant space is the kernel of the opposite coinvariant quotient. -/
theorem moving_twist : moving (twist ρ δ) = fixed ρ := by
  obtain ⟨a,ha⟩ := r.negative
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,x,_,rfl⟩
    apply (r.fixed_iff ha _).mpr
    rw [twist_apply]
    rcases r.signs g with hg|hg
    · rw [hg, one_smul, r.descends g hg, one_apply_eq_self, sub_self, map_zero]
    · rw [hg, r.negative_action ha hg, neg_one_smul, map_sub, map_neg, r.square ha]
      abel
  · intro x hx
    have hm := diff_mem (twist ρ δ) a (T := ⊤) (y := x) Submodule.mem_top
    rw [twist_apply,ha, (r.fixed_iff ha x).mp hx] at hm
    have h₂ : (-1 : ℂ) • x - x = ((-1 : ℂ) - 1) • x := by rw [sub_smul, one_smul]
    rw [h₂] at hm
    simpa only [inv_smul_smul₀ (show (-1 : ℂ) - 1 ≠ 0 by norm_num)] using
      (moving (twist ρ δ)).smul_mem ((-1 : ℂ) - 1)⁻¹ hm

theorem moving_at (ha : δ a = -1) :
    moving ρ = LinearMap.range (ρ a - 1) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,x,_,rfl⟩
    rcases r.signs g with hg|hg
    · rw [r.descends g hg, one_apply_eq_self, sub_self]
      exact Submodule.zero_mem _
    · exact ⟨x, by rw [r.negative_action ha hg]; rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact diff_mem ρ a (T := ⊤) (y := x) Submodule.mem_top

theorem rank [FiniteDimensional ℂ E] :
    finrank ℂ (E ⧸ moving ρ) = finrank ℂ (fixed ρ) := by
  obtain ⟨a,ha⟩ := r.negative
  have h : fixed ρ = LinearMap.ker (ρ a - 1) := by
    ext x
    rw [r.fixed_iff ha, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  have he := (ρ a - 1).finrank_range_add_finrank_ker
  rw [← h, ← r.moving_at ha] at he
  have hq := (moving ρ).finrank_quotient_add_finrank
  omega

/-- Both summands refer to the actual quotients, even for a higher-rank
stabilizer module. This is the rank step beyond Proposition 9.4. -/
theorem rank_pair [FiniteDimensional ℂ E] :
    finrank ℂ (E ⧸ moving ρ) + finrank ℂ (E ⧸ moving (twist ρ δ)) = finrank ℂ E := by
  rw [r.rank, r.moving_twist, add_comm, Submodule.finrank_quotient_add_finrank]

end Reflects

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Bundle
