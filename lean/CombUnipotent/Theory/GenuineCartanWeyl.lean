import CombUnipotent.Theory.GenuineCartanRows

/-! # The full normalizer test on the covered split Cartan -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (symplectic)
variable {n : ℕ} {G : Type} [Group G] {K : Subgroup G} {g : SignedPerm (Fin n)}

def auto (g : SignedPerm (Fin n)) : group n ≃* group n where
  toFun := change g
  invFun := change g⁻¹
  left_inv t := by rw [← change_mul,mul_inv_cancel,change_one]
  right_inv t := by rw [← change_mul,inv_mul_cancel,change_one]
  map_mul' := map_mul _

namespace Presentation
variable (M : Presentation K n)

/-- The compact normalizer acts through precisely the signed pullbacks,
including on the central sheets. -/
theorem normalizer (σ : group n ≃* group n) :
    (∃ w : K, ∀ t, w.val * M.includeH t = M.includeH (σ t) * w.val) ↔
      ∃ g : SignedPerm (Fin n), σ = auto g := by
  constructor
  · rintro ⟨w,hw⟩
    choose lift hl using GenuineCartan.onto n
    let q (a : Torus n) := torus n (σ (lift a))
    have hf (a : Torus n) : M.matrix w.val * axis n a = axis n (q a) * M.matrix w.val := by
      have he := congrArg M.matrix (hw (lift a))
      rw [map_mul,map_mul,M.projects,M.projects,hl] at he
      exact he
    obtain ⟨g,hg⟩ := signed (f := (M.matrix w.val).val) (q := q)
      (fun a x ↦ congrArg (fun u ↦ u.val x) (hf a))
    refine ⟨g,MulEquiv.ext fun t ↦ M.injective (mul_right_cancel (b := w.val) ?_)⟩
    exact (hw t).symm.trans (M.action (g := g) (w := w) (fun a ↦ by rw [hf,hg]) t)
  rintro ⟨g,rfl⟩
  exact M.realizes g

def Conjugate (χ ψ : group n →* ℂ) : Prop :=
  ∃ σ : group n ≃* group n, (∃ w : K, ∀ t, w.val * M.includeH t = M.includeH (σ t) * w.val) ∧
    ψ = χ.comp σ.toMonoidHom

theorem comparison (χ ψ : Character n) :
    M.Conjugate (twist χ) (twist ψ) ↔ (SplitVogan.relation .M n).r χ ψ := by
  rw [conjugate_iff]
  constructor
  · rintro ⟨σ,hw,he⟩
    obtain ⟨g,rfl⟩ := (M.normalizer σ).mp hw
    exact ⟨g,he⟩
  rintro ⟨g,he⟩
  exact ⟨auto g,M.realizes g,he⟩

end Presentation

end BMSZ.Theory.GenuineCartan
