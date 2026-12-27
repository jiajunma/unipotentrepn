import CombUnipotent.Analysis.IntegralCycleSpace

/-! # Splitting one more sign in the joint eigenspace decomposition -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {I : Type*} {L M N : Type u}
  [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {v : I → L → L} {w : I → M → M} {t : I → N → N}
  {A : Finset I} {ε : I → Bool} {i : I} {x : M}

def flipAt (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun ε j := if j = i then !(ε j) else ε j
  invFun ε j := if j = i then !(ε j) else ε j
  left_inv ε := by ext j; by_cases h : j = i <;> simp [h]
  right_inv ε := by ext j; by_cases h : j = i <;> simp [h]

theorem flipAt_same (i : I) (ε : I → Bool) : bit (flipAt i ε i) = -bit (ε i) := by
  simp [flipAt,bit_neg]

namespace System
variable (h : System w)
include h

theorem lower (hx : x ∈ space w (insert i A) ε) : x ∈ space w A ε :=
  h.mem.mpr (fun j hj ↦ h.mem.mp hx j (Finset.mem_insert_of_mem hj))

theorem split_sup (hi : i ∉ A) (ε : I → Bool) :
    space w (insert i A) ε ⊔ space w (insert i A) (flipAt i ε) = space w A ε := by
  have hf : space w A (flipAt i ε) = space w A ε := by
    ext x
    rw [h.mem,h.mem]
    have ht (j : I) (hj : j ∈ A) : flipAt i ε j = ε j := by
      simp [flipAt,show j ≠ i from fun h ↦ hi (h ▸ hj)]
    exact ⟨fun hv j hj ↦ (ht _ hj) ▸ hv j hj,
      fun hv j hj ↦ by rw [ht _ hj,hv _ hj]⟩
  apply le_antisymm (sup_le (fun _ hx ↦ h.lower hx) (fun _ hx ↦ hf ▸ h.lower hx))
  intro x hx
  refine Submodule.mem_sup.mpr ⟨_,h.extend hx i,_,h.extend (hf.ge hx) i,?_⟩
  rw [flipAt_same,neg_smul,← smul_add,add_add_add_comm,add_neg_cancel,add_zero,
    ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem split_inf (A : Finset I) (i : I) (ε : I → Bool) :
    space w (insert i A) ε ⊓ space w (insert i A) (flipAt i ε) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx,hy⟩
  have ha := h.mem.mp hx i (Finset.mem_insert_self _ _)
  have hb := h.mem.mp hy i (Finset.mem_insert_self _ _)
  rw [flipAt_same,neg_smul,ha,eq_neg_iff_add_eq_zero,← two_smul ℂ,smul_eq_zero] at hb
  have hz := hb.resolve_left (by norm_num)
  rw [smul_eq_zero] at hz
  exact hz.resolve_left (fun eq ↦ by simpa [eq] using bit_square (ε i))

theorem split_rank [FiniteDimensional ℂ M] (hi : i ∉ A) (ε : I → Bool) :
    finrank ℂ (space w A ε) = finrank ℂ (space w (insert i A) ε) +
      finrank ℂ (space w (insert i A) (flipAt i ε)) := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (space w (insert i A) ε) (space w (insert i A) (flipAt i ε))
  rwa [h.split_sup hi,h.split_inf,finrank_bot,add_zero] at hd

variable [FiniteDimensional ℂ M] [Fintype I]

theorem weight (A : Finset I) :
    2^A.card * (∑ ε, finrank ℂ (space w A ε)) = 2^Fintype.card I * finrank ℂ M := by
  induction A using Finset.induction_on with
  | empty =>
    have ht (ε : I → Bool) : space w ∅ ε = ⊤ := eq_top_iff.mpr
      (fun _ _ ↦ h.mem.mpr (by simp))
    have hr (ε : I → Bool) : finrank ℂ (space w ∅ ε) = finrank ℂ M := by
      rw [ht,finrank_top]
    simp [hr]
  | @insert i A hi ih =>
    have hg := Fintype.sum_equiv (flipAt i)
      (fun ε ↦ finrank ℂ (space w (insert i A) (flipAt i ε)))
      (fun ε ↦ finrank ℂ (space w (insert i A) ε)) (fun _ ↦ rfl)
    simp_rw [h.split_rank hi] at ih
    rw [Finset.sum_add_distrib,hg,← two_mul,← mul_assoc,← pow_succ] at ih
    rwa [Finset.card_insert_of_notMem hi]

theorem dimension : ∑ ε, finrank ℂ (space w Finset.univ ε) = finrank ℂ M := by
  have hm := h.weight Finset.univ
  rw [Finset.card_univ] at hm
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hm

end System

end BMSZ.Analysis.SectionTen.Moment.Cycle
