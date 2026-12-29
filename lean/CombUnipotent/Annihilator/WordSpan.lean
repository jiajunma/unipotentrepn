import CombUnipotent.Annihilator.Reorder
import CombUnipotent.Annihilator.IndependentWords
import Mathlib.Algebra.Group.Submonoid.Membership

/-! # The shifted basis theorem in the enveloping algebra -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J : Type}

variable {D : LieData} (b : Basis I ℂ D.L) (a : I → ℂ)

theorem generators (U : Submodule ℂ D.U) (h : (1 : D.U) ∈ U)
    (hs : ∀ i, D.shifted b a i ∈ U) (x : D.L) : D.gen x ∈ U := by
  have hu : Submodule.span ℂ (Set.range b) ≤ U.comap D.gen := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D.gen (b i) ∈ U
    have e : D.gen (b i) - algebraMap ℂ D.U (a i) ∈ U := hs i
    rw [Algebra.algebraMap_eq_smul_one] at e
    exact (U.sub_mem_iff_left (U.smul_mem _ h)).mp e
  rw [b.span_eq] at hu
  exact hu (Submodule.mem_top (x := x))

theorem letters (D : LieData) (x y : D.L) (c d : ℂ) :
    D.letter x c * D.letter y d - D.letter y d * D.letter x c = D.gen ⁅x,y⁆ := by
  rw [← LieAlgebra.ad_apply ℂ,D.bracket_gen]
  simp only [LieData.letter,sub_mul,mul_sub,
    (Algebra.commutes c (D.gen y)),(Algebra.commutes d (D.gen x)),
    (Algebra.commutes c (algebraMap ℂ D.U d))]
  abel

theorem swap_letters (i j : I) :
    D.shifted b a i * D.shifted b a j - D.shifted b a j * D.shifted b a i ∈
      interval (D.shifted b a) 0 2 := by
  rw [LieData.shifted,LieData.shifted,letters]
  apply generators b a
  · exact member (D.shifted b a) [] (by simp) (by simp)
  · intro k
    simpa only [word,List.map_singleton,List.prod_singleton] using
      (member (D.shifted b a) (m := 0) (n := 2) [k] (by simp) (by simp))

theorem all_words (U : Submodule ℂ D.U) (h : ∀ l, word (D.shifted b a) l ∈ U) : ⊤ ≤ U := by
  let s := Set.range (D.shifted b a)
  have ht : Algebra.adjoin ℂ s = ⊤ := by
    apply top_unique
    rw [← show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    exact generators b a (Algebra.adjoin ℂ s).toSubmodule (Subalgebra.one_mem _)
      (fun i ↦ Algebra.subset_adjoin (Set.mem_range_self i)) x
  have ht' : (Algebra.adjoin ℂ s).toSubmodule = ⊤ := by rw [ht]; rfl
  rw [← ht',Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro u hu
  change u ∈ Submonoid.closure s at hu
  have he : ∃ l, word (D.shifted b a) l = u := by
    induction hu using Submonoid.closure_induction_left with
    | one => exact ⟨[],rfl⟩
    | mul_left z hz _ _ ih =>
      obtain ⟨i,rfl⟩ := hz
      obtain ⟨l,rfl⟩ := ih
      exact ⟨i::l,rfl⟩
  obtain ⟨l,rfl⟩ := he
  exact h l

theorem spans (w : J → List I) (he : Function.Surjective fun j ↦ (w j : Multiset I)) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun j ↦ word (D.shifted b a) (w j)) := by
  apply all_words b a
  intro l
  refine rearrange _ (swap_letters b a) _ ?_ l (Nat.zero_le _)
  intro p _
  obtain ⟨j,hj⟩ := he (p : Multiset I)
  exact ⟨w j,Multiset.coe_eq_coe.mp hj.symm,Submodule.subset_span (Set.mem_range_self j)⟩

/-- Any one word per multiset gives a basis, even after translating
the basis vectors by arbitrary scalars in the enveloping algebra. -/
def basis (h : D.Reductive) (w : J → List I)
    (hw : Function.Bijective fun j ↦ (w j : Multiset I)) : Basis J ℂ D.U :=
  Basis.mk (independent b a w h hw.1) (spans b a w hw.2)

theorem basis_eq (h : D.Reductive) (w : J → List I)
    (hw : Function.Bijective fun j ↦ (w j : Multiset I)) (j : J) :
    basis b a h w hw j = word (D.shifted b a) (w j) := Basis.mk_apply _ _ _

end BMSZ.Counting.Continuation.AV.Word
