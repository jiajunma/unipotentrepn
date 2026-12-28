import CombUnipotent.Theory.MixedBoundFilteredGrowth

/-! # From a generating family closed under brackets to a finite filtration -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem scalar_span_comm {s : Set R} (h : ∀ x ∈ s, ∀ y ∈ s, x*y - y*x ∈ Submodule.span ℂ s)
    (x : R) (hx : x ∈ Submodule.span ℂ s) (y : R) (hy : y ∈ Submodule.span ℂ s) :
    x*y - y*x ∈ Submodule.span ℂ s := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul,mul_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact Submodule.smul_mem _ c ha
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | mem b hb => exact h a ha b hb
    | add b c _ _ hb hc =>
      rw [mul_add,add_mul,add_sub_add_comm]
      exact Submodule.add_mem _ hb hc
    | smul c b _ hb =>
      rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
      exact Submodule.smul_mem _ c hb

def of_generators (s : Set R) (hf : (Submodule.span ℂ s).FG)
    (h : ∀ x ∈ s, ∀ y ∈ s, x*y - y*x ∈ s) (ha : Algebra.adjoin ℂ s = ⊤) :
    Filtered R where
  V := Submodule.span ℂ (insert 1 s)
  fg := by
    rw [Submodule.span_insert]
    exact (Submodule.fg_span_singleton _).sup hf
  unit := by
    rw [Submodule.one_eq_span]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  commutator := scalar_span_comm (by
    rintro z (rfl|hz) w hw
    · simp
    rcases hw with rfl|hw
    · simp
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (h z hz w hw)))
  span := top_unique (ha.ge.trans (Algebra.adjoin_mono fun _ hx ↦
    Submodule.subset_span (Set.mem_insert_of_mem _ hx)))

end BMSZ.Theory.MixedBound
