import CombUnipotent.Annihilator.BorelTail

/-! # The presentation ideal and the complementary PBW coordinates -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)

variable (ν : B.Weight)

theorem nonempty_upper (l : List ι) (h : l ≠ []) :
    word (fun i ↦ R.upper ν (b i)) l ∈ R.relations ν := by
  induction l with
  | nil => exact (h rfl).elim
  | cons i l ih =>
    rw [word_cons]
    by_cases e : l = []
    · rw [e,show word (fun i ↦ R.upper ν (b i)) [] = 1 from rfl,mul_one]
      exact Submodule.subset_span ⟨b i,rfl⟩
    exact (R.relations ν).smul_mem _ (ih e)

theorem tail_relation (s : Multiset R.positive) (t : Multiset ι) (ht : t ≠ 0) :
    R.splitBasis b ν (s,t) ∈ R.relations ν := by
  rw [R.split_eq]
  exact (R.relations ν).smul_mem _ (R.nonempty_upper b ν t.toList (fun h ↦
    ht ((Multiset.coe_toList t).symm.trans ((Multiset.coe_eq_zero _).mpr h))))

theorem relations_eq_tails :
    (R.relations ν).restrictScalars ℂ = R.tails b ν := by
  refine le_antisymm (fun _ hu ↦ R.relations_subset b ν hu) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,t⟩,ht,rfl⟩
  exact R.tail_relation b ν s t ht

theorem no_constant {u : D.U} (hu : u ∈ R.relations ν) (s : Multiset R.positive) :
    (R.splitBasis b ν).coord (s,0) u = 0 := by
  rw [Basis.coord_apply]
  by_contra hn
  have h := R.relations_subset b ν hu
  exact (show (0 : Multiset ι) ≠ 0 from
    (R.splitBasis b ν).mem_span_image.mp h
      (show (s,0) ∈ ((R.splitBasis b ν).repr u).support from Finsupp.mem_support_iff.mpr hn)) rfl

theorem split_zero (s : Multiset R.positive) :
    R.splitBasis b ν (s,0) = word R.lower s.toList := by
  rw [R.split_eq,Multiset.toList_zero,show word (fun i ↦ R.upper ν (b i)) [] = 1 from rfl,
    mul_one]

theorem proper : R.relations ν ≠ ⊤ := by
  let β := Basis.ofVectorSpace ℂ B.b
  intro he
  have hx : R.splitBasis β ν (0,0) ∈ R.relations ν := he.ge Submodule.mem_top
  have hh := R.no_constant β ν hx 0
  rw [Basis.coord_apply,Basis.repr_self_apply,if_pos rfl] at hh
  exact one_ne_zero hh

end Flag.Roots
end BMSZ.Counting.Continuation.AV
