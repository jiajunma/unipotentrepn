import CombUnipotent.Annihilator.VermaWords
import CombUnipotent.Annihilator.Adjoint

/-! # Ordinary weight spaces and the shifted highest weight convention -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag
variable (B : Flag D) (M : Fibre D.U)

/-- Actual simultaneous eigenspaces, with no rho shift. -/
def spaceAt (μ : B.Weight) : Submodule ℂ M.V where
  carrier := {v | ∀ H : B.h, M.d (D.gen H.val) v = μ H • v}
  zero_mem' H := by rw [map_zero,smul_zero]
  add_mem' := by
    intro x y hx hy H
    rw [map_add,hx H,hy H,smul_add]
  smul_mem' := by
    intro c x hx H
    rw [map_smul,hx H,smul_comm]

theorem at_iff (μ : B.Weight) (x : M.V) :
    x ∈ B.spaceAt M μ ↔ ∀ H : B.h, M.d (D.gen H.val) x = μ H • x := Iff.rfl

end Flag

namespace Flag.Roots
variable (R : B.Roots) {M : Fibre D.U} {ν μ : B.Weight} {v : M.V}

def total (m : R.Exponents) : B.Weight := ∑ a : R.positive, m a • a.val

theorem total_cons (a : R.positive) (l : List R.positive) :
    R.total (R.counts (a::l)) = R.total (R.counts l) + a.val := by
  simp only [total,counts,List.count_cons,beq_iff_eq,add_smul,Finset.sum_add_distrib,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem highest_weight (h : R.relations ν ≤ PBW.relations M v) :
    v ∈ B.spaceAt M (ν - R.rho) := by
  intro H
  let X : B.b := ⟨H.val,B.le H.prop⟩
  have he : M.d (D.gen X.val - algebraMap ℂ D.U ((ν-R.rho) (B.pr X))) v = 0 :=
    h (Submodule.subset_span ⟨X,rfl⟩)
  rw [map_sub,LinearMap.sub_apply,AlgHom.commutes,B.fixes,sub_eq_zero] at he
  exact he

theorem negative_weight (h : v ∈ B.spaceAt M μ) (a : R.positive) :
    M.d (R.lower a) v ∈ B.spaceAt M (μ-a.val) := by
  intro H
  have e : D.gen H.val * R.lower a - R.lower a * D.gen H.val =
      (-a.val H) • R.lower a := by
    rw [lower,← D.bracket_gen,LieAlgebra.ad_apply,(R.negative_root a).2 H,map_smul]
    rfl
  have he := congrArg (fun u ↦ M.d u v) e
  rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    h H,map_smul,map_smul,LinearMap.smul_apply,neg_smul,sub_eq_iff_eq_add] at he
  rw [he,LinearMap.sub_apply,sub_smul,sub_eq_add_neg,add_comm]

theorem weight_word (h : R.relations ν ≤ PBW.relations M v) (l : List R.positive) :
    M.d (word R.lower l) v ∈ B.spaceAt M (ν-R.rho-R.total (R.counts l)) := by
  induction l with
  | nil => simpa [total,counts,word] using R.highest_weight h
  | cons a l ih =>
    rw [word_cons,map_mul,mul_apply_eq_comp,R.total_cons,← sub_sub]
    exact R.negative_weight ih a

end Flag.Roots
end BMSZ.Counting.Continuation.AV
