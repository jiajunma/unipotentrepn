import CombUnipotent.Annihilator.TailCoordinates
import CombUnipotent.Annihilator.VermaGenerator
import CombUnipotent.Annihilator.VermaWords

/-! # The basis of every cyclic Verma realization -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {M : Fibre D.U} {v : M.V} {ν : B.Weight}

def lowerVector (M : Fibre D.U) (v : M.V) (s : Multiset R.positive) :=
  M.d (word R.lower s.toList) v

theorem lower_independent (hk : PBW.relations M v = R.relations ν) :
    LinearIndependent ℂ (R.lowerVector M v) := by
  let b := Basis.ofVectorSpace ℂ B.b
  apply linearIndependent_iff'.mpr
  intro s g hg i hi
  let U := ∑ j ∈ s, g j • R.splitBasis b ν (j,0)
  have hu : U ∈ R.relations ν := by
    rw [← hk]
    change PBW.onVector M v U = 0
    unfold U
    simp only [map_sum,map_smul,R.split_zero]
    exact hg
  have he := R.no_constant b ν hu i
  unfold U at he
  rw [map_sum,Finset.sum_eq_single_of_mem i hi] at he
  · simpa only [map_smul,Basis.coord_apply,Basis.repr_self_apply,ite_true,smul_eq_mul,
      mul_one] using he
  · intro j _ hji
    rw [map_smul,Basis.coord_apply,Basis.repr_self_apply,if_neg,smul_zero]
    exact fun e ↦ hji (congrArg Prod.fst e)

theorem lower_span (h : R.Generates ν M v) :
    ⊤ ≤ Submodule.span ℂ (Set.range (R.lowerVector M v)) := by
  let b := Basis.ofVectorSpace ℂ B.b
  let S := Submodule.span ℂ (Set.range (R.lowerVector M v))
  have hs : Submodule.span ℂ (Set.range (R.splitBasis b ν)) ≤ S.comap (PBW.onVector M v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s,t⟩,rfl⟩
    change M.d (R.splitBasis b ν (s,t)) v ∈ S
    by_cases ht : t = 0
    · rw [ht,R.split_zero]
      exact Submodule.subset_span (show R.lowerVector M v s ∈ Set.range (R.lowerVector M v) from ⟨s,rfl⟩)
    have he : M.d (R.splitBasis b ν (s,t)) v = 0 := h.1 (R.tail_relation b ν s t ht)
    rw [he]
    exact S.zero_mem
  intro x _
  obtain ⟨u,rfl⟩ := h.2 x
  exact hs ((R.splitBasis b ν).mem_span u)

/-- Multiplicities remember the empty word even in rank zero. -/
def multiplicities : Multiset R.positive ≃ R.Exponents :=
  Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite

theorem counts_toList (m : R.Exponents) :
    R.counts (R.multiplicities.symm m).toList = m := by
  have he (s : Multiset R.positive) : R.counts s.toList = R.multiplicities s := by
    funext i
    have h (l : List R.positive) : R.counts l i = (l : Multiset R.positive).count i := by
      induction l with
      | nil => simp [counts]
      | cons a l ih =>
        by_cases e : a = i
        · subst a
          simpa [counts,List.count_cons,← Multiset.cons_coe] using ih
        · simpa [counts,List.count_cons,← Multiset.cons_coe,Multiset.count_cons_of_ne (Ne.symm e),e]
            using ih
    rw [h,Multiset.coe_toList]
    rfl
  rw [he,Equiv.apply_symm_apply]

theorem verma_pbw : R.VermaPBW := by
  intro μ X x hk hx
  let b := Basis.mk (R.lower_independent hk) (R.lower_span (M := X) (v := x) (ν := μ) ⟨hk.ge,hx⟩)
  refine ⟨b.reindex R.multiplicities,fun m ↦ ⟨_,R.counts_toList m,?_⟩⟩
  rw [Basis.reindex_apply]
  exact Basis.mk_apply _ _ _

theorem simple_exists (μ : B.Weight) : ∃ X : Fibre D.U, R.IsSimpleQuotient μ X :=
  (R.simple_quotient_iff μ).mpr (R.proper μ)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
