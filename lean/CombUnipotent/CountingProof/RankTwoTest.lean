import CombUnipotent.CountingProof.CartanPair

/-! # A rank two test for the orientation in (8.4) and (8.16) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

namespace RankTwo

/-- In rank two H₁ is the entire group W′₂. -/
theorem all_even : H Unit = even (Doubled Unit) := by
  apply le_antisymm H_le
  intro g hg
  refine ⟨⟨1,fun _ ↦ rfl⟩,?_⟩
  rintro ⟨⟨⟩,_|_⟩
  · rfl
  · have he := mem_even.mp hg
    rw [parity_apply,Fintype.prod_prod_type] at he
    simp only [Fintype.prod_unique,Fintype.prod_bool] at he
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (g.sq ((),false)))
      (he.trans (g.sq ((),false)).symm)

/-- The two dominant representatives for (2,2), in doubled coordinates. -/
def weight (b : Bool) (x : Doubled Unit) : ℤ := if b && x.2 then -1 else 1

def occurs (χ : H Unit →* ℂ) (b : Bool) : Prop :=
  ∀ g : H Unit, Fixes (weight b) g.val → χ g = 1

def s : H Unit := ⟨permute (swap Unit),swap_mem⟩

theorem comparison :
    occurs eta false ∧ ¬occurs etaStar false ∧ ¬occurs eta true ∧ occurs etaStar true := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g h
    have he := h ((),false)
    simpa [weight,eta_apply,eq_comm] using he
  · intro h
    have hn := h s (by intro x; simp [weight,s])
    norm_num [s,etaStar_apply] at hn
  · intro h
    have hn := h (reorder Unit s) (by
      rintro ⟨⟨⟩,_|_⟩ <;> norm_num [s,weight,reorder,alternate])
    change etaStar s = 1 at hn
    norm_num [s,etaStar_apply] at hn
  · intro g h
    have he := h ((),false)
    rw [etaStar_apply,Fintype.prod_unique]
    cases hb : (g.val.π ((),false)).2 <;> norm_num [weight,hb] at he ⊢ <;>
      simp [← he]

theorem labels :
    branch 2 (negatives (weight false)) = .II ∧
    branch 2 (negatives (weight true)) = .I := by
  norm_num [branch,negatives,weight,show (Finset.univ : Finset (Doubled Unit)) =
    {((),false),((),true)} from by decide]
  decide +kernel

/-- The sign character in truncated induction and the final sign
twist cancel on the stabilizer. In the two possible rank-two tests the
transported eta, and only that one, gives exactly (8.4). -/
theorem rank_two (b : Bool) :
    (occurs etaStar b ↔ branch 2 (negatives (weight b)) = .I) ∧
    (occurs eta b ↔ branch 2 (negatives (weight b)) = .II) := by
  obtain ⟨h,k,m,n⟩ := comparison
  cases b <;> simp [labels.1,labels.2,h,k,m,n]

end RankTwo

end BMSZ.Counting.Paired
