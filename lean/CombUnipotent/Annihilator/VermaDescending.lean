import CombUnipotent.Annihilator.LowerPowerRange
import CombUnipotent.Annihilator.StringLifting

/-! # Passing through a simple root embedding at negative integral parameters
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator

theorem primitive_trans {ν μ ξ : B.Weight}
    (h : R.primitiveIn ν μ) (k : R.primitiveIn μ ξ) : R.primitiveIn ν ξ := by
  obtain ⟨f,hi,hf⟩ := R.embedding h
  obtain ⟨v,hv,hr⟩ := k
  exact ⟨f v,compose_primitive _ _ f hf hi (R.relations ξ) v hv (fun _ ha ↦ hr ha)⟩

/-- If the simple string through the generator embeds the reflected
module, a primitive vector of negative rank one weight comes from it. -/
theorem primitive_descent {ν μ : B.Weight} (a : R.simples) (k : ℕ)
    (hk : ν (R.coroot a.val.val) = (k : ℂ) + 1)
    (hm : ∀ j : ℕ, (μ - R.rho) (R.coroot a.val.val) ≠ j)
    (h : R.primitiveIn ν μ) : R.primitiveIn (R.reflect a.val ν) μ := by
  let w := (R.presented ν).d (R.lower a.val ^ (k+1)) (R.vector ν)
  have hr := R.reflected_relations (R.presented_kernel ν).ge a k hk
  obtain ⟨f,hi,he,hf⟩ := R.embed_vector (R.presented_kernel ν) (R.presented_cyclic ν)
    (R.presented_kernel _) (R.presented_cyclic _) w
    (R.power_ne_zero (R.presented_kernel ν) a.val (k+1)) hr
  obtain ⟨x,hx,hxr⟩ := h
  have hx' := R.in_lower_image f hf (R.vector ν) (R.presented_cyclic ν) a (k+1)
    ⟨_,he⟩ hm x hxr
  obtain ⟨v,hv,hrel⟩ := pull_primitive _ _ f hf hi (R.relations μ) x hx
    (fun _ ha ↦ hxr ha) hx'
  exact ⟨v,hv,fun _ ha ↦ hrel _ ha⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
