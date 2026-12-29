import CombUnipotent.Annihilator.LowerEmbedding
import CombUnipotent.Annihilator.SingularVector

/-! # Primitive vectors as a criterion for embeddings
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- The Verma module of shifted parameter $ν$ contains a nonzero
primitive vector of shifted weight $μ$. -/
def primitiveIn (ν μ : B.Weight) : Prop :=
  ∃ x : (R.presented ν).V, x ≠ 0 ∧ R.relations μ ≤ PBW.relations (R.presented ν) x

theorem simple_primitive (ν : B.Weight) (a : R.simples) (k : ℕ)
    (hk : ν (R.coroot a.val.val) = (k : ℂ) + 1) :
    R.primitiveIn ν (R.reflect a.val ν) := R.singular_vector a k hk

theorem embedding {ν μ : B.Weight} (h : R.primitiveIn ν μ) :
    ∃ f : (R.presented μ).V →ₗ[ℂ] (R.presented ν).V, Function.Injective f ∧
      ∀ a y, f ((R.presented μ).d a y) = (R.presented ν).d a (f y) := by
  obtain ⟨x,hx,hr⟩ := h
  obtain ⟨f,hi,_,hf⟩ := R.embed_vector (R.presented_kernel ν) (R.presented_cyclic ν)
    (R.presented_kernel μ) (R.presented_cyclic μ) x hx hr
  exact ⟨f,hi,hf⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
