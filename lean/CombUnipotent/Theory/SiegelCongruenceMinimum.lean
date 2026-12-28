import CombUnipotent.Theory.SiegelCongruenceHeight

/-! # The lowest height has a highest vector -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

def Lowest (U : Submodule ℂ (Poly (Slot (Fin n)))) (m : Exponents (Fin n)) :=
  ∀ q ∈ U, ∀ d, q.coeff d ≠ 0 → height m ≤ height d

theorem JointWeight.raising (h : JointWeight p m) (hu : Proj.Stable U) (hp : p ∈ U)
    (hm : Lowest U m) (i j : Fin n) (hij : i < j) :
    field (row i j) p = 0 := by
  apply MvPolynomial.ext
  intro d
  suffices hd : (field (row i j) p).coeff d = 0 by simpa using hd
  by_contra hn
  have hr := hm _ (hu i j p hp) d hn
  have ha (s : Fin n) : (pderiv (j,s) p * X (i,s)).coeff d = 0 := by
    by_contra ht
    exact hr.not_gt (h.descent (Nat.add_lt_add_right hij _) ht)
  have hb (s : Fin n) : (pderiv (s,j) p * X (s,i)).coeff d = 0 := by
    by_contra ht
    exact hr.not_gt (h.descent (Nat.add_lt_add_left hij _) ht)
  apply hn
  rw [field_row]
  simp only [AddMonoidAlgebra.coeff_add,add_apply,coeff_sum,ha,hb,Finset.sum_const_zero,add_zero]

theorem highest_in (hu : Proj.Stable U) (hs : U ≤ space n) (hn : U ≠ ⊥) :
    ∃ q ∈ U, q ≠ 0 ∧ ∃ χ, Highest q χ := by
  obtain ⟨p,hp,hp'⟩ := U.ne_bot_iff.mp hn
  obtain ⟨d,hd⟩ := lead Pivot hp'
  let S := {m : Exponents (Fin n) | ∃ q ∈ U, q.coeff m ≠ 0}
  obtain ⟨m,⟨q,hq,hq'⟩,hmin⟩ :=
    (measure height).wf.has_min S ⟨d,p,hp,hd.1⟩
  have hm : Lowest U m := fun r hr b hb ↦ le_of_not_gt (hmin b ⟨r,hr,hb⟩)
  obtain ⟨f,hf,hf',h⟩ := select hu hq hq'
  exact ⟨f,hf,fun he ↦ hf' (by simp [he]),fun i ↦ (degree m i : ℂ),
    hs hf,h.raising hu hf hm,h⟩

end BMSZ.Theory.SiegelCongruence
