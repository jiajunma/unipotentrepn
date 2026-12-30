import CombUnipotent.Annihilator.HighestCoefficient
import CombUnipotent.Annihilator.LowerBracket

/-! # Left multiplication on the highest coefficient of a Verma module -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)
  {ι : Type} (b : Basis ι ℂ B.b) (ν : B.Weight)

/-- Reordering a nonempty negative word never introduces a constant. -/
theorem lower_nonempty (a c : R.positive) :
    R.lower a * R.lower c - R.lower c * R.lower a ∈ Word.interval R.lower 1 2 := by
  rw [lower,lower,← D.bracket_gen,LieAlgebra.ad_apply]
  by_cases hn : ⁅R.negative a,R.negative c⁆ = 0
  · rw [hn,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨d,r,he⟩ := R.negative_bracket a c hn
  rw [he,map_smul]
  apply Submodule.smul_mem
  simpa only [word,List.map_singleton,List.prod_singleton,lower] using
    (Word.member R.lower (m := 1) (n := 2) [d] (by simp) (by simp))

theorem top_lower_word (l : List R.positive) (hl : 1 ≤ l.length) :
    R.highestCoefficient b ν (word R.lower l) = 0 := by
  refine Word.rearrange _ R.lower_nonempty (R.highestCoefficient b ν).ker ?_ l hl
  intro p hp
  let t := (p : Multiset R.positive)
  have ht : t ≠ 0 := by
    intro h
    have h₀ := (Multiset.coe_eq_zero p).mp h
    simp [h₀] at hp
  refine ⟨t.toList,Multiset.coe_eq_coe.mp (Multiset.coe_toList t).symm,?_⟩
  rw [LinearMap.mem_ker,R.empty_tail,ite_eq_right ht]

theorem top_negative (a : R.positive) (u : D.U) :
    R.highestCoefficient b ν (R.lower a * u) = 0 := by
  have hu := (R.splitBasis b R.rho).mem_span u
  induction hu using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨⟨s,t⟩,rfl⟩ := hv
    rw [R.split_eq,← mul_assoc,R.top_borel_word,← word_cons,
      R.top_lower_word b ν _ (by simp),zero_mul]
  | zero => rw [mul_zero,map_zero]
  | add _ _ _ _ h k => rw [mul_add,map_add,h,k,add_zero]
  | smul _ _ _ h => rw [mul_smul_comm,map_smul,h,smul_zero]

theorem top_lower_span {X : D.L} (hx : X ∈ Submodule.span ℂ (Set.range R.negative))
    (u : D.U) : R.highestCoefficient b ν (D.gen X * u) = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨a,rfl⟩ := hy
    exact R.top_negative b ν a u
  | zero => rw [map_zero,zero_mul,map_zero]
  | add _ _ _ _ h k => rw [map_add,add_mul,map_add,h,k,add_zero]
  | smul _ _ _ h => rw [map_smul,smul_mul_assoc,map_smul,h,smul_zero]

theorem top_left_cartan (H : B.h) (u : D.U) :
    R.highestCoefficient b ν (D.gen H.val * u) =
      (ν-R.rho) H * R.highestCoefficient b ν u := by
  have hu := (R.splitBasis b R.rho).mem_span u
  induction hu using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨⟨s,t⟩,rfl⟩ := hv
    rw [R.split_eq,← mul_assoc,R.top_borel_word,R.top_borel_word,← mul_assoc]
    congr 1
    cases e : s.toList with
    | nil =>
      have ht := R.top_borel b ν 1 (B.intoBorel H)
      rw [one_mul,show (B.intoBorel H).val = H.val from rfl,
        show B.pr (B.intoBorel H) = H from B.fixes H,R.coefficient_one,one_mul] at ht
      simpa only [word,List.map_nil,List.prod_nil,mul_one,R.coefficient_one] using ht
    | cons a l =>
      have ht : D.gen H.val * R.lower a =
          (-a.val) H • R.lower a + R.lower a * D.gen H.val := by
        rw [← sub_eq_iff_eq_add,lower,← D.bracket_gen,LieAlgebra.ad_apply,
          (R.negative_root a).2 H,map_smul]
      rw [word_cons,← mul_assoc,ht,add_mul,smul_mul_assoc,mul_assoc,
        map_add,map_smul,R.top_negative,R.top_negative,smul_zero,add_zero,mul_zero]
  | zero => rw [mul_zero,map_zero,mul_zero]
  | add _ _ _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
  | smul _ _ _ h => rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]

end BMSZ.Counting.Continuation.AV.Flag.Roots
