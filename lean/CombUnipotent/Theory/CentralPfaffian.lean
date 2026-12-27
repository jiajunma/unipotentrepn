import CombUnipotent.Theory.PrimitivePaper

/-! # The Pfaffian coordinate at a half-neutral element in even dimension -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate


namespace Pfaffian
open Analysis.SectionTen.InductionStep.Neutral

def value (xs : DualPart) : ℂ := (Center.point (values xs)).prod

theorem zeros_iff (xs : DualPart) :
    2 * (positives xs).length = xs.sum ↔ ∀ x ∈ xs, x % 2 = 0 := by
  induction xs with
  | nil => simp [positives]
  | cons x xs ih =>
    have := length_le xs
    rw [positives_cons,List.length_append,row_length,List.sum_cons,List.forall_mem_cons,← ih]
    omega

theorem prod_iff (xs : DualPart) : value xs ≠ 0 ↔ zeros xs = 0 := by
  have hz (l : List ℂ) : l.prod ≠ 0 ↔ 0 ∉ l := by
    induction l <;> simp_all [eq_comm]
  rw [value,hz]
  have he (a : ℕ) : ((↑(Int.ofNat a) : ℂ) / 2 = 0) ↔ a = 0 := by simp
  simp only [Center.point,values,List.map_map,Function.comp_def,List.mem_map,he]
  have hn : 0 ∉ positives xs := fun h ↦ (lt_irrefl 0) (positive xs 0 h)
  simp [Neutral.parameter,hn,List.mem_replicate]

theorem very_even (xs : DualPart) (hd : xs.sum % 2 = 0) :
    value xs ≠ 0 ↔ ∀ x ∈ xs, x % 2 = 0 := by
  rw [prod_iff,← zeros_iff]
  have := length_le xs
  unfold zeros
  omega

theorem good_empty (xs : DualPart) (hd : xs.sum % 2 = 0) :
    value xs ≠ 0 ↔ goodRows xs .D = [] :=
  (very_even xs hd).trans very_even_good_empty

end Pfaffian

end BMSZ.Theory
