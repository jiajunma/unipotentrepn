import CombUnipotent.AC.HomRemainder
import CombUnipotent.AC.HomStraighten

/-! # Representatives in the shifted smaller algebra -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

variable (c : ℂ)

theorem discard_multiply (x : Family.linear.U n) :
    ∀ u ∈ discarded n c, embed n x * u ∈ discarded n c ∧ u * embed n x ∈ discarded n c := by
  induction x using matrix_induction with
  | gen i j =>
    intro u hu
    rw [embed_apply,add_mul,mul_add]
    refine ⟨Submodule.add_mem _ (discard_cell_left c i j hu) ?_,
      Submodule.add_mem _ (discard_cell_right c i j hu) ?_⟩
    · unfold halfTrace
      split
      · rw [smul_mul_assoc,one_mul]; exact Submodule.smul_mem _ _ hu
      rw [zero_mul]; exact Submodule.zero_mem _
    unfold halfTrace
    split
    · rw [mul_smul_comm,mul_one]; exact Submodule.smul_mem _ _ hu
    rw [mul_zero]; exact Submodule.zero_mem _
  | scalar a =>
    intro u hu
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,
      mul_one,one_mul]
    exact ⟨Submodule.smul_mem _ _ hu,Submodule.smul_mem _ _ hu⟩
  | add x y hx hy =>
    intro u hu
    rw [map_add,add_mul,mul_add]
    exact ⟨Submodule.add_mem _ (hx u hu).1 (hy u hu).1,Submodule.add_mem _ (hx u hu).2 (hy u hu).2⟩
  | mul x y hx hy =>
    intro u hu
    rw [map_mul,mul_assoc,← mul_assoc u]
    exact ⟨(hx _ (hy u hu).1).1,(hy _ (hx u hu).2).2⟩

theorem cell_range (i j : Fin n) (v : Family.linear.U n) :
    cell i j * embed n v ∈ LinearMap.range (embed n).toLinearMap := by
  have h : cell i j = embed n (generator i j) - halfTrace 1 i j := by
    rw [embed_apply,add_sub_cancel_right]
  rw [h,sub_mul,← map_mul]
  apply Submodule.sub_mem _ (LinearMap.mem_range_self (embed n).toLinearMap _)
  unfold halfTrace
  split
  · rw [smul_mul_assoc,one_mul]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self (embed n).toLinearMap _)
  rw [zero_mul]
  exact Submodule.zero_mem _

theorem representative (z : Family.linear.U (n+1)) :
    ∃ u, z - embed n u ∈ discarded n c := by
  let R := LinearMap.range (embed n).toLinearMap
  let J := discarded n c
  have h1 : (1 : Family.linear.U (n+1)) ∈ J ⊔ R :=
    Submodule.mem_sup_right ⟨1,map_one (embed n)⟩
  have hd (i : Fin n) (v) : down i * v ∈ J ⊔ R :=
    Submodule.mem_sup_left (discard_down c i v)
  have hu (i : Fin n) (v) : v * up i ∈ J ⊔ R :=
    Submodule.mem_sup_left (discard_up c i v)
  have hc (v) (hv : v ∈ J ⊔ R) : corner n * v ∈ J ⊔ R := by
    obtain ⟨a,ha,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    change corner n * (a + embed n u) ∈ J ⊔ R
    rw [mul_add,corner_embed]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (discard_corner_left c ha)) ?_
    have e := discard_corner c (embed n u)
    rw [shiftedCorner,mul_sub,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one] at e
    exact Submodule.mem_sup.mpr ⟨_,e,_,R.smul_mem c (LinearMap.mem_range_self _ u),
      sub_add_cancel _ _⟩
  have he (i j : Fin n) (v) (hv : v ∈ J ⊔ R) : cell i j * v ∈ J ⊔ R := by
    obtain ⟨a,ha,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    change cell i j * (a + embed n u) ∈ J ⊔ R
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_,discard_cell_left c i j ha,_,cell_range i j u,rfl⟩
  obtain ⟨a,ha,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (span_last (J ⊔ R) h1 hd hu hc he z)
  refine ⟨u,?_⟩
  change a + embed n u - embed n u ∈ J
  rwa [add_sub_cancel_right]

end LastBlock

end BMSZ.AC.TypeA
