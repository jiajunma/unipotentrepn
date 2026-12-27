import CombUnipotent.Cartans.RealParameterRootTest

/-! # Parity of the affine displacement in doubled coordinates -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {I : Type} {s : Analysis.Kind}

open CartanB CartanB.Langlands Roots
variable {J : Type} (m : Bool)

theorem coordinate_sign (g : SignedPerm I) (i : I) :
    (unitSign g (g.π i)).val = if g.ε i = -1 then -1 else 1 := by
  simp [unitSign, apply_ite]

theorem displacement (w : IntegralWeyl I J) (ν : I ⊕ J → ℤ) (i : I ⊕ J) :
    (-1 : ℂ) ^ (act m w ν ((blocks w).π i) - ν i) =
      if i.isRight = m then (blocks w).ε i else 1 := by
  have h := congrFun (weight_act m w ν) ((blocks w).π i)
  change weight m _ _ = lattice (Equiv.refl _) (blocks w) _ ((blocks w).π i) at h
  have hh : ((blocks w).π i).isRight = i.isRight := by cases i <;> rfl
  rw [weight_apply, hh, lattice_apply, coordinate_sign, refl_symm, refl_apply,
    weight_apply] at h
  simp only [neg_one_zpow_eq_ite,Int.even_iff]
  rcases (blocks w).signs i with hi|hi <;> norm_num [hi] at h ⊢
  all_goals first | omega | split_ifs at * <;> first | rfl | omega

theorem sign_sum (f : I → ℤ) (t : Finset I) :
    (-1 : ℂ) ^ (∑ i ∈ t, f i) = ∏ i ∈ t, (-1 : ℂ) ^ f i := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ (by norm_num), ih]

variable [Fintype I] [Fintype J]

theorem total_sign (w : IntegralWeyl I J) (ν : I ⊕ J → ℤ) :
    (-1 : ℂ) ^ total (act m w ν - ν) =
      if m then parity w.2 else parity w.1 := by
  rw [total_sub, total, total, ← Equiv.sum_comp (blocks w).π, ← Finset.sum_sub_distrib,
    sign_sum]
  simp_rw [displacement m w ν]
  rw [Fintype.prod_sum_type]
  obtain ⟨g,h⟩ := w
  cases m <;> simp [parity_apply]

theorem even_iff (w : IntegralWeyl I J) (ν : I ⊕ J → ℤ) :
    Even (total (act m w ν - ν)) ↔ (if m then parity w.2 else parity w.1) = 1 := by
  rw [← total_sign m w ν, neg_one_zpow_eq_ite]
  split <;> norm_num [*]

end BMSZ.Counting.RealTorus.Coherent.Signed
