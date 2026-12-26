import CombUnipotent.Symmetric.OrbitCharts

/-! # The three actual Hom dimensions for a factor in (7.7) -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}
open Wreath.Source
abbrev S (n : ℕ) := Perm (Fin n)

namespace Cartans

def none (n : ℕ) : Cartans n where
  I := Empty
  term := Empty.elim

def even (n : ℕ) (eps : Bool) : Cartans n :=
  if h : ∃ t, n = 2*t then
    let t := h.choose
    h.choose_spec.symm ▸ paired t eps
  else none n

theorem even_paired (t : ℕ) (eps : Bool) : even (2*t) eps = paired t eps := by
  have h : ∃ j, 2*t = 2*j := ⟨t,rfl⟩
  rw [even,dite_eq_left h]
  have he : h.choose = t := by have := h.choose_spec; omega
  have aux (j : ℕ) (h : 2*j = 2*t) (e : j = t) : h ▸ paired j eps = paired t eps := by
    subst j
    rfl
  exact aux h.choose h.choose_spec.symm he

theorem even_mult (eps : Bool) (p : Nat.Partition n) :
    finrank ℂ ((young p).IntertwiningMap (even n eps).rep) =
      Matching.coreDim eps (partitionDiagram p) := by
  by_cases h : ∃ t, n = 2*t
  · obtain ⟨t,rfl⟩ := h
    rw [even_paired,paired_mult]
  · have hn : (partitionDiagram p).card ≠ 2 * ((partitionDiagram p).card/2) := by
      rw [partitionDiagram_card]
      exact fun e ↦ h ⟨_,e⟩
    rw [even,dite_eq_right h,multiplicity,Matching.coreDim,dite_eq_right hn,places,Nat.card_sigma]
    let : IsEmpty (none n).I := inferInstanceAs (IsEmpty Empty)
    exact Fintype.sum_empty _

abbrev mult (T : Cartans n) (p : Nat.Partition n) :=
  finrank ℂ ((young p).IntertwiningMap T.rep)

theorem at_real (P : YoungDiagram) :
    (real P.card).mult (part P) = Nat.card (Matching.RealTerms P) := by
  rw [mult,real_mult,part_eq]

theorem at_unitary (P : YoungDiagram) (pq : Orbit.Signs) :
    (unitary P.card pq).mult (part P) = Nat.card (Matching.UnitaryAt P pq) := by
  rw [mult,unitary_mult,part_eq]

theorem at_even (P : YoungDiagram) (eps : Bool) :
    (even P.card eps).mult (part P) = Matching.coreDim eps P := by
  rw [mult,even_mult,part_eq]

end Cartans

end BMSZ.Counting.Symmetric
