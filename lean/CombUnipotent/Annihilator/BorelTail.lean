import CombUnipotent.Annihilator.FlagBasis

/-! # Nonempty Borel tails span the left ideal of defining relations -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)

variable (ν : B.Weight)

/-- The PBW words with a nonempty Borel part. -/
def tails : Submodule ℂ D.U :=
  Submodule.span ℂ (R.splitBasis b ν '' {p | p.2 ≠ 0})

theorem upper_closed (i j : ι) :
    R.upper ν (b i) * R.upper ν (b j) - R.upper ν (b j) * R.upper ν (b i) ∈
      Word.interval (fun k ↦ R.upper ν (b k)) 1 2 := by
  have h : Submodule.span ℂ (Set.range b) ≤
      (Word.interval (fun k ↦ R.upper ν (b k)) 1 2).comap (R.upper ν) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change R.upper ν (b k) ∈ Word.interval _ 1 2
    simpa only [word,List.map_singleton,List.prod_singleton] using
      (Word.member (fun k ↦ R.upper ν (b k)) (m := 1) (n := 2) [k] (by simp) (by simp))
  have he : D.gen ⁅(b i).val,(b j).val⁆ = R.upper ν ⁅b i,b j⁆ := by
    rw [R.upper_eq,LieData.letter,B.bracket,map_zero,map_zero,sub_zero]
    rfl
  rw [R.upper_eq ν (b i),R.upper_eq ν (b j),Word.letters,he]
  exact h (b.mem_span _)

theorem tails_word (s : Multiset R.positive) (l : List ι) (hl : 1 ≤ l.length) :
    word R.lower s.toList * word (fun i ↦ R.upper ν (b i)) l ∈ R.tails b ν := by
  let U := (R.tails b ν).comap (LinearMap.mul ℂ D.U (word R.lower s.toList))
  refine Word.rearrange _ (R.upper_closed b ν) U ?_ l hl
  intro p hp
  let t := (p : Multiset ι)
  have ht : t ≠ 0 := by
    intro h
    have h₀ := (Multiset.coe_eq_zero p).mp h
    simp [h₀] at hp
  refine ⟨t.toList,Multiset.coe_eq_coe.mp (Multiset.coe_toList t).symm,?_⟩
  change word R.lower s.toList * _ ∈ R.tails b ν
  rw [← R.split_eq b ν s t]
  exact Submodule.subset_span ⟨(s,t),ht,rfl⟩

theorem append_upper (u : D.U) (x : B.b) : u * R.upper ν x ∈ R.tails b ν := by
  have hu := (R.splitBasis b ν).mem_span u
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨s,t⟩,rfl⟩ := hv
    have hx := b.mem_span x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have hm := R.tails_word b ν s (t.toList ++ [i]) (by simp)
      rw [R.split_eq,mul_assoc]
      simpa only [word,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
        using hm
    | zero => rw [map_zero,mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add,mul_add]; exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem relations_subset {u : D.U} (hu : u ∈ R.relations ν) : u ∈ R.tails b ν := by
  suffices ∀ z, z * u ∈ R.tails b ν by simpa using this 1
  unfold relations at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    exact fun z ↦ R.append_upper b ν z x
  | zero => intro z; rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => intro z; rw [mul_add]; exact Submodule.add_mem _ (h z) (k z)
  | smul c v _ h => intro z; rw [smul_eq_mul,← mul_assoc]; exact h _

end Flag.Roots
end BMSZ.Counting.Continuation.AV
