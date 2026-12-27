import CombUnipotent.Analysis.IntegralCompareTheory

/-! # Transferring an ideal power bound between arbitrary good filtrations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}

variable (ha : F.act = G.act) {I : Ideal (Poly V)} {n : ℕ}
    (hI : power G.Gr I n = ⊥)
include hI

theorem compare_drop (k : ℤ) : I^n • F.compare G ha k ≤ F.compare G ha (k-1) := by
  refine Submodule.smul_le.mpr (fun p hp x hx ↦ ?_)
  obtain ⟨y,hy⟩ := (mem_compare ha).mp hx
  have h : p • y = 0 := hI.le (Submodule.smul_mem_smul hp (Submodule.mem_top : y ∈ ⊤))
  have he := hy.poly ha p
  rw [h] at he
  exact (related_kernel ha).mp he

theorem compare_repeat {k : ℤ} (ht : F.compare G ha k = ⊤) (m : ℕ) :
    power F.Gr I (n*m) ≤ F.compare G ha (k-m) := by
  induction m with
  | zero => simp only [mul_zero,power_zero,Nat.cast_zero,sub_zero,ht,le_refl]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (n*m) n,power,pow_add,Submodule.mul_smul, Nat.cast_succ,← sub_sub]
    refine le_trans ?_ (compare_drop ha hI (k-m))
    exact Submodule.smul_mono le_rfl ih

variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}

include ha in
theorem compare_nilpotent (hF : Good P i t F) (hG : Good P i t G) :
    ∃ m, power F.Gr I m = ⊥ := by
  obtain ⟨k,hk⟩ := compare_top hF hG ha
  obtain ⟨l,hl⟩ := compare_top hG hF ha.symm
  let m := (k+l+1).toNat
  have hm : k-(m:ℤ) ≤ -l-1 := by unfold m; omega
  exact ⟨n*m,bot_unique ((compare_repeat ha hI hk m).trans
    ((compare_mono ha hm).trans (compare_bottom hl).le))⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
