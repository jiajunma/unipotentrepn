import CombUnipotent.Moment.Profiles

/-! # The signed rank profile determines and is determined by the multiplicities -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {e : Module.End ℂ V} {E : SYD}

theorem split {P : Submodule ℂ V} (h : ∀ x ∈ P, C.S x ∈ P) :
    (eigenspace C.S 1 ⊓ P) ⊔ (eigenspace C.S (-1) ⊓ P) = P := by
  refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
  intro x hx
  apply Submodule.mem_sup.mpr
  refine ⟨(2 : ℂ)⁻¹ • (x + C.S x),⟨?_,?_⟩,(2 : ℂ)⁻¹ • (x - C.S x),⟨?_,?_⟩,?_⟩
  · apply Submodule.smul_mem
    rw [mem_eigenspace_iff,map_add,C.S_sq,one_smul,add_comm]
  · exact P.smul_mem _ (P.add_mem hx (h x hx))
  · apply Submodule.smul_mem
    rw [mem_eigenspace_iff,map_sub,C.S_sq,neg_one_smul,neg_sub]
  · exact P.smul_mem _ (P.sub_mem hx (h x hx))
  · rw [← smul_add,add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem drop_cols (E : SYD) (n : ℕ) : E.cols.drop n = cols (E.drop n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← List.tail_drop,ih,tail_cols,List.tail_drop]

variable [FiniteDimensional ℂ V]

theorem total (he : e ∈ C.p) (n : ℕ) :
    powerRank e n = (ranks C e n).1 + (ranks C e n).2 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (part C e n 1) (part C e n (-1))
  have hd : Disjoint (part C e n 1) (part C e n (-1)) :=
    (Space.graded C).pieces.disjoint.mono inf_le_left inf_le_left
  rw [hd.eq_bot,finrank_bot,add_zero,part,part,split C (fun _ ↦ stable_image C he n)] at hh
  exact hh

theorem columns_of_profile (he : e ∈ C.p)
    (h : ∀ n, ranks C e n = sig (E.drop n)) : HasColumns e E.cols := by
  intro n
  rw [total C he,h,drop_cols,sig_total]

theorem reads_iff (he : e ∈ C.p) :
    Reads C e E ↔ ∀ n, ranks C e n = sig (E.drop n) := by
  constructor
  · intro r n
    obtain ⟨m,hm⟩ := r.nilpotent
    let P (k : ℕ) := ranks C e k = sig (E.drop k)
    have hv (k : ℕ) (hk : m + E.length ≤ k) : P k := by
      unfold P
      rw [ranks_vanish C hm (by omega),List.drop_eq_nil_of_le (by omega)]
      rfl
    have h : P n ∧ P (n+1) := by
      refine Nat.decreasingInduction' (motive := fun k ↦ P k ∧ P (k+1))
        (n := m + E.length + n) ?_ (by omega) ⟨hv _ (by omega),hv _ (by omega)⟩
      intro i _ _ hi
      obtain ⟨h₁,h₂⟩ := hi
      unfold P at h₁ h₂ ⊢
      have hs := profile_step C he i
      rw [r.rows,h₁,h₂,← drop_step] at hs
      exact ⟨add_right_cancel hs,h₁⟩
    exact h.1
  · intro h
    refine ⟨(columns_of_profile C he h).nilpotent,fun i ↦ ?_⟩
    have hs := profile_step C he i
    rw [h,h,h,drop_step] at hs
    exact (add_right_cancel (add_right_cancel hs)).symm

theorem Reads.columns {C : ClassicalSpace V} (r : Reads C e E) (he : e ∈ C.p) :
    HasColumns e E.cols :=
  columns_of_profile C he ((reads_iff C he).mp r)

theorem Reads.signature {C : ClassicalSpace V} (r : Reads C e E) (he : e ∈ C.p) :
    E.sig = C.gradingSignature :=
  ((reads_iff C he).mp r 0).symm.trans (ranks_zero C e)

theorem Reads.naive {C : ClassicalSpace V} (r : Reads C e E) (he : e ∈ C.p) :
    sig E.tail = (Mode.gradeRank C e 1,Mode.gradeRank C e (-1)) := by
  rw [← List.drop_one,← (reads_iff C he).mp r,ranks_one]

end Signed

end BMSZ.Moment
