import CombUnipotent.Theory.GenuineCartanCentralizer

/-! # All real normalizers act through the compact normalizers -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (symplectic)
variable {n : ℕ} {G : Type} [Group G] {K : Subgroup G} {g : SignedPerm (Fin n)}

namespace Presentation
variable (M : Presentation K n)

theorem full (σ : group n ≃* group n) :
    (∃ w : G, ∀ t, w * M.includeH t = M.includeH (σ t) * w) ↔
      ∃ k : K, ∀ t, k.val * M.includeH t = M.includeH (σ t) * k.val := by
  constructor
  · rintro ⟨w,hw⟩
    choose lift hl using GenuineCartan.onto n
    let q (a : Torus n) := torus n (σ (lift a))
    have hf (a : Torus n) : M.matrix w * axis n a = axis n (q a) * M.matrix w := by
      have he := congrArg M.matrix (hw (lift a))
      rw [map_mul,map_mul,M.projects,M.projects,hl] at he
      exact he
    obtain ⟨g,hg⟩ := signed (f := (M.matrix w).val) (q := q)
      (fun a x ↦ congrArg (fun u ↦ u.val x) (hf a))
    obtain ⟨k,hk⟩ := M.onto ⟨(compact g).val,(compact g).property.1⟩
    have hK : k ∈ K := M.maximal _ (by rw [hk]; exact (compact g).property)
    have hc (a) : M.matrix k * axis n a = axis n (q a) * M.matrix k := by
      rw [hk,hg]
      exact rotates g a
    have hd (a) : M.matrix (k⁻¹*w) * axis n a = axis n a * M.matrix (k⁻¹*w) := by
      rw [map_mul,map_inv,mul_assoc,hf,← mul_assoc,← mul_assoc]
      congr 1
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hc,mul_inv_cancel_right]
    obtain ⟨a,ha⟩ := centralizer hd
    obtain ⟨u,hu⟩ := M.preimage _ _ ha
    have hw' : w = k * M.includeH u := by rw [hu,mul_inv_cancel_left]
    refine ⟨⟨k,hK⟩,fun t ↦ ?_⟩
    change k * _ = _ * k
    have h := hw t
    rw [hw',mul_assoc k,← map_mul,mul_comm u t,map_mul,← mul_assoc,← mul_assoc] at h
    exact mul_right_cancel h
  rintro ⟨k,hk⟩
  exact ⟨k.val,hk⟩

/-- Real conjugation by any element of the ambient group. -/
def RealConjugate (χ ψ : group n →* ℂ) : Prop :=
  ∃ σ : group n ≃* group n, (∃ w : G, ∀ t, w * M.includeH t = M.includeH (σ t) * w) ∧
    ψ = χ.comp σ.toMonoidHom

theorem compact_iff (χ ψ : group n →* ℂ) :
    M.RealConjugate χ ψ ↔ M.Conjugate χ ψ := by
  simp only [RealConjugate,Conjugate,M.full]

end Presentation

end BMSZ.Theory.GenuineCartan
