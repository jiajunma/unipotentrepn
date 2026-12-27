import CombUnipotent.Theory.GenuineCartanWeyl

/-! # Recovering the two sheets from the parabolic character -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (symplectic)
variable {n : ℕ} {G : Type} [Group G] {K : Subgroup G} {g : SignedPerm (Fin n)}

variable {P : Subgroup G}

/-- The data of the actual defining representation, the parabolic and
its square root. The matrix and compact character separate the elements
of the compact cover. -/
structure Data (K P : Subgroup G) (n : ℕ) where
  matrix : G →* (symplectic n).realGroup
  onto : Function.Surjective matrix
  maximal : ∀ w, (matrix w).val ∈ (symplectic n).compactGroup → w ∈ K
  diagonal : ∀ v a, matrix v = axis n a → v ∈ P
  line : K →* ℂ
  central : ∃ k : K, matrix k = 1 ∧ line k = -1
  separate : ∀ k l : K, matrix k = matrix l → line k = line l → k = l
  root : P →* ℂ
  signs : ∀ h : P, ∀ a, matrix h = axis n a → root h ^ 2 = orientation n a
  agree : ∀ h : P, ∀ k : K, h.val = k.val → root h = line k

namespace Data
variable (D : Data K P n)

theorem unique (x y : P) (hm : D.matrix x = D.matrix y) (hr : D.root x = D.root y) :
    x = y := by
  let t := x⁻¹ * y
  have ht : D.matrix t = 1 := by
    change D.matrix (x.val⁻¹ * y.val) = _
    rw [map_mul,map_inv,hm,inv_mul_cancel]
  let k : K := ⟨t.val,D.maximal _ (by rw [ht]; exact (symplectic n).compactGroup.one_mem)⟩
  have hk : D.line k = 1 := by
    rw [← D.agree t k rfl]
    change D.root (x⁻¹ * y) = _
    rw [map_mul,map_inv,hr,inv_mul_cancel₀ (IsUnit.ne_zero (IsUnit.map _ (Group.isUnit _)))]
  have he : k = 1 := D.separate _ _ (ht.trans (map_one _).symm) (hk.trans (map_one _).symm)
  exact inv_mul_eq_one.mp (show x⁻¹ * y = 1 from Subtype.ext (congrArg (fun z : K ↦ z.val) he))

theorem exists_lift (t : group n) :
    ∃ x : P, D.matrix x = axis n (torus n t) ∧ D.root x = phase n t := by
  obtain ⟨v,hv⟩ := D.onto (axis n (torus n t))
  let x : P := ⟨v,D.diagonal _ _ hv⟩
  have he : D.root x ^ 2 = phase n t ^ 2 := (D.signs x _ hv).trans (square t).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hr|hr
  · exact ⟨x,hv,hr⟩
  obtain ⟨k,hk,hc⟩ := D.central
  let z : P := ⟨k.val,D.diagonal _ 1 (hk.trans (map_one _).symm)⟩
  refine ⟨z*x,?_,?_⟩
  · change D.matrix (k.val*v) = _
    rw [map_mul,hk,one_mul,hv]
  rw [map_mul,D.agree z k rfl,hc,hr,neg_one_mul,neg_neg]

end Data

end BMSZ.Theory.GenuineCartan
