import CombUnipotent.Annihilator.WeightRows
import CombUnipotent.Annihilator.Integral

/-! # Choosing a separating regular dominant output in the same coset -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem strictly_dominant (ν : B.Weight) :
    R.RegularWeight ν ∧ R.DominantWeight ν ↔
      ∀ α ∈ R.positive, ∀ m : ℕ, ν (R.coroot α) ≠ -(m : ℂ) := by
  constructor
  · rintro ⟨hr,hd⟩ α hα (_|m)
    · simpa using hr α hα
    · simpa using hd α hα m
  · intro h
    exact ⟨fun α hα ↦ by simpa using h α hα 0,fun α hα m ↦ by simpa using h α hα (m+1)⟩

theorem dominant_shift {ν d : B.Weight} (hr : R.RegularWeight ν)
    (hd : R.DominantWeight ν) (hi : d ∈ R.weightGroup)
    (h : R.DominantWeight d) (n : ℕ) :
    R.RegularWeight (ν + n • d) ∧ R.DominantWeight (ν + n • d) := by
  rw [R.strictly_dominant]
  intro α hα m e
  obtain ⟨k,hk⟩ := hi α hα
  cases k with
  | negSucc k => exact (h _ hα k) (by simpa using hk)
  | ofNat k =>
    have hx : d (R.coroot α) = (k : ℂ) := by simpa using hk
    apply (R.strictly_dominant ν).mp ⟨hr,hd⟩ α hα (m+n*k)
    rw [LinearMap.add_apply,LinearMap.smul_apply,hx,nsmul_eq_mul] at e
    push_cast
    linear_combination e

namespace Lattice
variable {R} (Q : R.Lattice) (lam : B.Weight)

theorem regular_ray (h : RootGeometry R) (d : Q.Q) (hr : R.RegularWeight d.val) :
    (Q.weights lam).Ray d := by
  intro w hw
  let x := (Q.weights lam).lin w d - d
  have hx : x.val ≠ 0 := fun e ↦ hw (h.free _ hr (sub_eq_zero.mp e))
  intro m n e
  have he : (m : ℂ) • x.val = (n : ℂ) • x.val := by
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    exact congrArg Subtype.val e
  exact Nat.cast_injective (R := ℂ) (smul_left_injective ℂ hx he)

/-- The difference from the prescribed input is allowed to be any
element of Q. At most finitely many points on the ray fail separation. -/
theorem auxiliary (h : RootGeometry R) (q : Q.Q) :
    ∃ p : Q.Q, R.RegularWeight (lam+p.val) ∧ R.DominantWeight (lam+p.val) ∧
      (Q.weights lam).Separates q p := by
  have := h.finite
  obtain ⟨x,hx,hxd⟩ := Q.regular lam h
  obtain ⟨d,hd,hr⟩ := Q.regular 0 h
  rw [zero_add] at hd hr
  obtain ⟨n,hn,_⟩ := (Q.weights lam).common q x q d (Q.regular_ray lam h d hd)
  have he := R.dominant_shift hx hxd (Q.integral d.prop) hr n
  rw [add_assoc] at he
  exact ⟨x+n • d,he.1,he.2,hn⟩

end Lattice
end BMSZ.Counting.Continuation.AV.Flag.Roots
