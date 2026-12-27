import CombUnipotent.Analysis.SphericalRootsOpposition

/-! # Simple-reflection bookkeeping for the full restricted root inventory -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Inventory
open RootDensity Finset

abbrev Forms (r : ℕ) := Coord r → ℝ
abbrev Table (r : ℕ) := Fin r → Forms r

variable {r : ℕ} (R : Signature)

def term (f : Forms r → ℤ) (x y : Forms r) := f (x+y) + f (x-y)

def pairSum (f : Forms r → ℤ) (v : Table r) :=
  ∑ i, ∑ j, if i < j then term f (v i) (v j) else 0

def score (f : Forms R.rank → ℤ) (v : Table R.rank) :=
  (R.pair:ℤ) * pairSum f v +
    ∑ i, ((R.short:ℤ) * f (v i) + (R.long:ℤ) * f (2 * v i))

def rows (g : Coord r → Coord r) : Table r := fun i t ↦ g t i

def tally (f : Forms R.rank → ℤ) (g : Coord R.rank → Coord R.rank) :=
  ∑ a : R.Positive, f (fun t ↦ R.rootVal (g t) a)

theorem tally_eq (f : Forms R.rank → ℤ) (g : Coord R.rank → Coord R.rank) :
    tally R f g = score R f (rows g) := by
  rw [tally,Fintype.sum_sigma,score,pairSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool,
    Signature.rootVal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply congrArg (· + ((R.short:ℤ) * f (rows g i) + (R.long:ℤ) * f (2 * rows g i)))
  rw [← Finset.sum_filter,show univ.filter (i < ·) = Ioi i by ext; simp,Finset.mul_sum]
  simp only [term,mul_add]
  exact Finset.sum_attach (Ioi i) (fun j ↦
    (R.pair:ℤ) * f (rows g i + rows g j) + (R.pair:ℤ) * f (rows g i - rows g j))

variable (f : Forms r → ℤ) (v : Table r)

theorem exchange (i j : Fin r) (h : i.val + 1 = j.val) :
    pairSum f (v ∘ Equiv.swap i j) - pairSum f v =
      f (-(v i - v j)) - f (v i - v j) := by
  let e := Equiv.swap i j
  let F (a b : Fin r) := if a < b then term f (v a) (v b) else 0
  have hp : pairSum f v = ∑ a, ∑ b, F (e a) (e b) := by
    simp only [Equiv.sum_comp]
    exact (Equiv.sum_comp e (fun a ↦ ∑ i, F a i)).symm
  have he (a b : Fin r) :
      (if a < b then term f (v (e a)) (v (e b)) else 0) - F (e a) (e b) =
        (if a = i then if b = j then term f (v j) (v i) else 0 else 0) -
        (if a = j then if b = i then term f (v i) (v j) else 0 else 0) := by
    have hs : ∀ a, e a = if a = i then j else if a = j then i else a :=
      fun a ↦ Equiv.swap_apply_def _ _ _
    simp only [F,hs]
    split_ifs <;> omega
  rw [hp,pairSum,← Finset.sum_sub_distrib]
  change (∑ a, ((∑ b, if a < b then term f (v (e a)) (v (e b)) else 0) - ∑ b, F (e a) (e b))) = _
  simp only [← Finset.sum_sub_distrib,he]
  simp [Finset.sum_sub_distrib,Finset.sum_ite_irrel,term,neg_sub]
  rw [add_comm (v j)]
  ring

theorem pair_flip (i : Fin r) (h : i.val + 1 = r) :
    pairSum f (Function.update v i (-v i)) = pairSum f v := by
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha : a < b
  · have hn : a ≠ i := by omega
    rw [ite_eq_left ha,ite_eq_left ha,Function.update_of_ne hn]
    by_cases hb : b = i
    · subst b
      rw [Function.update_self,term,term,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
    rw [Function.update_of_ne hb]
  rw [ite_eq_right ha,ite_eq_right ha]

theorem score_swap (F : Forms R.rank → ℤ) (V : Table R.rank)
    (i j : Fin R.rank) (h : i.val + 1 = j.val) :
    score R F (V ∘ Equiv.swap i j) - score R F V =
      (R.pair:ℤ) * (F (-(V i - V j)) - F (V i - V j)) := by
  rw [score,score,← exchange F V i j h,mul_sub]
  have he := Equiv.sum_comp (Equiv.swap i j)
    (fun a ↦ (R.short:ℤ) * F (V a) + (R.long:ℤ) * F (2 * V a))
  simp only [Function.comp_apply,he]
  ring

theorem score_flip (F : Forms R.rank → ℤ) (V : Table R.rank)
    (i : Fin R.rank) (h : i.val + 1 = R.rank) :
    score R F (Function.update V i (-V i)) - score R F V =
      (R.short:ℤ) * (F (-V i) - F (V i)) +
      (R.long:ℤ) * (F (-(2 * V i)) - F (2 * V i)) := by
  rw [score,score,pair_flip F V i h,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [Function.update_self,mul_neg]
    ring
  · intro a _ ha
    rw [Function.update_of_ne ha,sub_self]
  simp

end BMSZ.Analysis.Positive.ClassicalRoots.Inventory
