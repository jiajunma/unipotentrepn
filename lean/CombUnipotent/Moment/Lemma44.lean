import CombUnipotent.Moment.Powers
import CombUnipotent.Orbit.ComplexExistence

/-! # Lemma 4.4 from the power ranks of the two moment maps -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open DualPart

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {e : Module.End ℂ V}
  {xs : DualPart}

omit [FiniteDimensional ℂ W] in
theorem moments_skew (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    C.momentLeft D f ∈ C.g ∧ C.momentRight D f ∈ D.g := by
  constructor
  · intro x y
    rw [momentLeft,comp_apply,comp_apply,C.bilAdjoint_spec_left D hd,
      C.bilAdjoint_spec,neg_add_cancel]
  · intro x y
    rw [momentRight,comp_apply,comp_apply,← C.bilAdjoint_spec,
      C.bilAdjoint_spec_left D hd,neg_add_cancel]

omit [FiniteDimensional ℂ V] in
theorem naive_size (h : HasColumns e xs) : xs.tail.sum = finrank ℂ (range e) := by
  have h₁ := (h 1).symm
  rw [powerRank,pow_one,List.drop_one] at h₁
  exact h₁

theorem columns {f : V →ₗ[ℂ] W} (hn : (D.B.restrict (range f)).Nondegenerate)
    (hc : HasColumns (C.momentLeft D f) xs) :
    HasColumns (C.momentRight D f) (momentDescent xs (finrank ℂ W)) := by
  intro n
  unfold momentDescent
  cases n with
  | zero =>
    have hk := (C.range_nondegenerate_iff D f).mp hn
    rw [Orbit.rank_zero,List.drop_zero,sum_addFirst,naive_size hc,
      ← (C.descentEquiv D f hk).finrank_eq, Nat.add_sub_of_le (Submodule.finrank_le _)]
  | succ n =>
    have ht (ys : DualPart) (k : ℕ) : ys.drop (k+1) = ys.tail.drop k := by
      rw [← List.drop_one,List.drop_drop,add_comm]
    rw [power_rank C D f hn,hc,ht _ (n+1),ht _ n,ht _ n,tail_addFirst]

/-- Descent is taken on the regular locus. The column rule includes a vacant
first column and arbitrary padding by zero columns. -/
theorem lemma_4_4 (hd : C.IsHoweDual D) (he : e ∈ C.g) (hc : HasColumns e xs) :
    (full.Attained C D e ↔ xs.tail.sum ≤ finrank ℂ W) ∧
    (xs.tail.sum ≤ finrank ℂ W →
      ∃ u ∈ D.g, C.momentRight D '' full.over C D e = full.orbit D u ∧
        ∀ v ∈ full.orbit D u, v ∈ D.g ∧ HasColumns v (momentDescent xs (finrank ℂ W))) := by
  have hi := full_attained_iff C D hd he
  rw [← naive_size hc] at hi
  refine ⟨hi,fun h ↦ ?_⟩
  obtain ⟨f,hf⟩ := (full.attained_iff C D hd e).mp (hi.mpr h)
  have hg := (moments_skew C D hd f).2
  refine ⟨_,hg,full.descent C D hd hf,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨D.conj_mem_g ha hg,(columns C D hf.2.2 (by rw [hf.2.1]; exact hc)).conj a⟩

end Mode

end BMSZ.Moment
