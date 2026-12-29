import CombUnipotent.AC.Defect
import CombUnipotent.Homogeneous.PositiveClasses

/-! # All four losses and the test by orbitwise ranks -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Cayley.KS Homogeneous
open scoped Classical Fibres TensorProduct


namespace Bundles

variable {α : Type} {P : Fibres α} {m : ℕ} {z a s i p q d : Classes P}
  {l : ℕ → Classes P}

/-- The three steps of the upper bound. The letter p denotes the class of
the kernel of the first projection, and q that of the second. The last
two kinds of kernel arise in the filtered algebraic comparison. -/
def Chain (P : Fibres α) (m : ℕ) (z a s i p q d : Classes P) (l : ℕ → Classes P) : Prop :=
  let o := classOrder P
  o.le 0 i ∧ o.le i s ∧ o.le s a ∧ o.le a z ∧
  p ∈ Homogeneous.actual P ∧ q ∈ Homogeneous.actual P ∧
  d ∈ Homogeneous.actual P ∧ (∀ n, l n ∈ Homogeneous.actual P) ∧
  a = s + p ∧ s = i + q ∧ z = a + d + ∑ n ∈ Finset.range m, l n ∧
  z - i = q + p + d + ∑ n ∈ Finset.range m, l n ∧
  (complexRank P i = complexRank P z ↔ i = z) ∧
  (i = z ↔ q = 0 ∧ p = 0 ∧ d = 0 ∧ ∀ n < m, l n = 0)

theorem chain (hi : i ∈ Homogeneous.actual P) (hp : p ∈ Homogeneous.actual P)
    (hq : q ∈ Homogeneous.actual P) (hd : d ∈ Homogeneous.actual P)
    (hl : ∀ n, l n ∈ Homogeneous.actual P) (ha : a = s + p) (hs : s = i + q)
    (hz : z = a + d + ∑ n ∈ Finset.range m, l n) : Chain P m z a s i p q d l := by
  letI := classOrder P
  letI : IsOrderedAddMonoid (Classes P) := {
    add_le_add_left := fun x y h w ↦ by
      change (classOrder P).le (x+w) (y+w)
      rw [classOrder_iff,add_sub_add_right_eq_sub]
      exact h }
  have pos {x : Classes P} (h : x ∈ Homogeneous.actual P) : 0 ≤ x := by
    change (classOrder P).le 0 x
    rwa [classOrder_iff,sub_zero]
  have h₁ : i ≤ s := hs.symm ▸ le_add_of_nonneg_right (pos hq)
  have h₂ : s ≤ a := ha.symm ▸ le_add_of_nonneg_right (pos hp)
  have h₃ : a ≤ z := by
    rw [hz]
    exact (le_add_of_nonneg_right (pos hd)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun n _ ↦ pos (hl n))))
  have ht : z = i + (q+p+d) + ∑ n ∈ Finset.range m, l n := by
    rw [hz,ha,hs]
    simp only [add_assoc]
  refine ⟨pos hi,h₁,h₂,h₃,hp,hq,hd,hl,ha,hs,hz,?_,?_,?_⟩
  · rw [ht,add_assoc i,add_sub_cancel_left]
  · refine ⟨fun he ↦ ?_,fun he ↦ congrArg _ he⟩
    have hzi : z-i ∈ Homogeneous.actual P := h₁.trans (h₂.trans h₃)
    exact (sub_eq_zero.mp (actual_rank_zero hzi (by rw [map_sub,he,sub_self]))).symm
  · have hqp := add_nonneg (pos hq) (pos hp)
    rw [no_loss (add_nonneg hqp (pos hd)) (fun n ↦ pos (hl n)) ht,
      add_eq_zero_iff_of_nonneg hqp (pos hd),add_eq_zero_iff_of_nonneg (pos hq) (pos hp)]
    simp only [and_assoc]

end Bundles

end BMSZ.AC
