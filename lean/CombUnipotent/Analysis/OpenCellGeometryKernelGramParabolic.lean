import CombUnipotent.Analysis.OpenCellGeometryKernelGramAdjoint

/-! # The products in (7.10) and (7.11) need no uniqueness of factors -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}

/-- The images of P, the small Levi factor R, and the unipotent radical N
in H. Only the indicated existence of product decompositions is used. -/
structure Parabolic (ι : G →* H) (η : S →* H) (κ : X →* H) where
  P : Subgroup H
  R : Subgroup H
  N : Subgroup H
  compact : ∀ h, ∃ p ∈ P, ∃ k, h = p * κ k
  levi : ∀ p ∈ P, ∃ g r, r ∈ R ∧ ∃ n ∈ N, p = ι g * r * n
  subgroup : ∀ h, (∃ s, h = η s) ↔ (∃ r ∈ R, ∃ n ∈ N, h = r * n)
  commute : ∀ g r, r ∈ R → Commute (ι g) r
  radical : ∀ g n, n ∈ N → ι g * n * (ι g)⁻¹ ∈ N

namespace Parabolic
variable (Q : Parabolic ι η κ)

include Q in
theorem normalize (g s) : ∃ t, ι g * η s = η t * ι g := by
  obtain ⟨r,hr,n,hn,hs⟩ := (Q.subgroup _).mp ⟨s,rfl⟩
  obtain ⟨t,ht⟩ := (Q.subgroup _).mpr
    ⟨r,hr,_,Q.radical g n hn,rfl⟩
  exact ⟨t,by rw [hs,← ht,mul_assoc r _ (ι g),inv_mul_cancel_right,← mul_assoc,
    (Q.commute g r hr).eq,mul_assoc]⟩

include Q in
theorem factor (h : H) : ∃ g k s, h = η s * (ι g⁻¹ * κ k) := by
  obtain ⟨p,hp,k,rfl⟩ := Q.compact h
  obtain ⟨g,r,hr,n,hn,rfl⟩ := Q.levi p hp
  obtain ⟨s,hs⟩ := (Q.subgroup _).mpr ⟨r,hr,n,hn,rfl⟩
  obtain ⟨t,ht⟩ := Q.normalize g s
  exact ⟨g⁻¹,k,t,by rw [inv_inv,mul_assoc (ι g),hs,ht,mul_assoc]⟩

end Parabolic
end Gram
end BMSZ.Analysis.OpenCell.Induction
