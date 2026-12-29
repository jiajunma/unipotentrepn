import CombUnipotent.Annihilator.CharacterPolynomial
import CombUnipotent.Annihilator.SingularVector
import CombUnipotent.Annihilator.GeneratedOrbits

/-! # Shifted Weyl invariance of the central character -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem reflection_line (c : Central R) (a : R.simples) (μ δ : B.Weight)
    (hm : μ (R.coroot a.val.val) = 1) (hd : δ (R.coroot a.val.val) = 1)
    (t : ℂ) : c.χ (μ + t • δ) = c.χ (R.reflect a.val (μ + t • δ)) := by
  apply AlgHom.ext
  intro z
  obtain ⟨p,hp⟩ := R.character_polynomial μ δ c z
  obtain ⟨q,hq⟩ := R.character_polynomial (R.reflect a.val μ) (R.reflect a.val δ) c z
  have he : p = q := by
    apply p.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨k,rfl⟩
    have hk : (μ + (k : ℂ) • δ) (R.coroot a.val.val) = (k : ℂ) + 1 := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hm,hd,mul_one,add_comm]
    change p.eval (k : ℂ) = q.eval (k : ℂ)
    rw [hp,hq,R.integral_reflection c a k hk,map_add,map_smul]
  rw [map_add,map_smul,← hp,← hq,he]

theorem character_reflect (c : Central R) (a : R.simples) (ν : B.Weight) :
    c.χ ν = c.χ (R.reflect a.val ν) := by
  let t := ν (R.coroot a.val.val) - 1
  let δ := (2 : ℂ)⁻¹ • a.val.val
  have hd : δ (R.coroot a.val.val) = 1 := by
    unfold δ
    rw [LinearMap.smul_apply,smul_eq_mul,R.pair _ a.val.prop]
    norm_num
  have hm : (ν - t • δ) (R.coroot a.val.val) = 1 := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hd,mul_one]
    exact sub_sub_cancel _ _
  simpa only [sub_add_cancel] using R.reflection_line c a _ δ hm hd t

theorem character_invariant (c : Central R) (ν : B.Weight) (w : R.weyl) :
    c.χ ν = c.χ (w.val ν) := by
  refine StringOperator.preserved_by_generators (fun g : R.weyl ↦ fun x ↦ g.val x)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) _ (R.generated R.root_geometry)
    (fun x ↦ c.χ ν = c.χ x) ?_ ?_ w ν rfl
  · rintro _ ⟨a,rfl⟩ x
    exact (R.reflect a.val).symm_apply_apply x
  rintro _ ⟨a,rfl⟩ x h
  exact h.trans (R.character_reflect c a x)

theorem centre_of_separation (h : ∀ μ ν : B.Weight,
    R.canonical.χ μ = R.canonical.χ ν → ∃ w : R.weyl, w.val μ = ν) : CentreTheorem R := by
  apply R.centre_iff.mpr
  intro c μ ν
  constructor
  · rw [R.canonical_eq μ c,R.canonical_eq ν c]
    exact h μ ν
  rintro ⟨w,rfl⟩
  exact R.character_invariant c μ w

end Flag.Roots
end BMSZ.Counting.Continuation.AV
