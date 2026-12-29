import CombUnipotent.Annihilator.HighestLine

/-! # A unique occurrence of the head in the given series -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

theorem single_term {I : Type} (a : I → ℕ) {l : List I} (he : (l.map a).sum = 1) :
    ∃ i s, l.Perm (i::s) ∧ a i = 1 ∧ ∀ j ∈ s, a j = 0 := by
  induction l with
  | nil => simp at he
  | cons j s ih =>
    rw [List.map_cons,List.sum_cons] at he
    by_cases h : a j = 0
    · obtain ⟨i,t,ht,hi,hu⟩ := ih (by omega)
      refine ⟨i,j::t,(ht.cons j).trans (List.Perm.swap _ _ _),hi,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      exact hu k hk
    refine ⟨j,s,List.Perm.refl _,by omega,?_⟩
    intro k hk
    have h0 : (s.map a).sum = 0 := by omega
    clear he ih
    induction s with
    | nil => simp at hk
    | cons b l ih =>
      rw [List.map_cons,List.sum_cons] at h0
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      exact ih hk (by omega)

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem only_head (h : R.Lowered) (d : R.PositiveDirection) (ν μ : B.Weight)
    (hi : Z.label μ ∈ Z.factors ν)
    (hd : finrank ℂ (B.spaceAt (Y.obj (Z.label μ)) (ν-R.rho)) = 1) : μ = ν := by
  have := Module.nontrivial_of_finrank_eq_succ (n := 0) hd
  obtain ⟨x,hne⟩ := exists_ne (0 : B.spaceAt (Y.obj (Z.label μ)) (ν-R.rho))
  have hn : x.val ≠ 0 := fun e ↦ hne (Subtype.ext e)
  obtain ⟨v,_,hv,hg⟩ := (Z.quotient μ).2
  exact R.antisymm_total d (Z.label_le h ν μ hi)
    (R.weight_le h (ν := μ) (M := Y.obj (Z.label μ)) (v := v) ⟨hv,hg⟩ x.prop hn)

theorem first_factor (h : R.Lowered) (d : R.PositiveDirection)
    (all : Function.Surjective Z.label) (ν : B.Weight) :
    ∃ s : List I, (Z.factors ν).Perm (Z.label ν :: s) ∧ Z.label ν ∉ s := by
  obtain ⟨i,s,hp,hi,hs⟩ := single_term _ (Z.head_sum h d ν)
  obtain ⟨μ,rfl⟩ := all i
  obtain rfl := Z.only_head h d ν μ (hp.mem_iff.mpr List.mem_cons_self) hi
  exact ⟨s,hp,fun he ↦ one_ne_zero (hi.symm.trans (hs _ he))⟩

theorem label_injective (h : R.Lowered) (d : R.PositiveDirection) :
    Function.Injective Z.label := by
  have step (ν μ : B.Weight) (he : Z.label ν = Z.label μ) : ∃ m, ν-μ = R.total m := by
    obtain ⟨v,_,hv,hg⟩ := (Z.quotient ν).2
    have hu := Z.quotient μ
    rw [← he] at hu
    obtain ⟨x,hx,hx',_⟩ := hu.2
    exact R.weight_le h (ν := ν) (M := Y.obj (Z.label ν)) (v := v)
      ⟨hv,hg⟩ (R.highest_weight hx') hx
  exact fun μ ν he ↦ R.antisymm_total d (step ν μ he.symm) (step μ ν he)

end Standards
end BMSZ.Counting.Continuation.AV
