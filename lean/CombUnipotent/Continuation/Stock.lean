import CombUnipotent.Continuation.Catalogue

/-! # Ordered bipartitions on one integral Weyl factor -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

/-- One factor of the integral Weyl group in the neutral coordinates. -/
def factorGroup (c : Component) : Subgroup (SignedPerm c.I) :=
  if c.b.full then ⊤ else even c.I

theorem subgroup_le (c : Component) : c.subgroup ≤ factorGroup c := by
  cases h : c.b.full <;> simp [Component.subgroup, factorGroup, h]

def put (c : Component) : c.subgroup →* factorGroup c := Subgroup.inclusion (subgroup_le c)

variable {c : Component} {p q : Pair}

abbrev stock (hp : Ranked c p) : Representation ℂ (factorGroup c) (whole c p hp).rep.V :=
  (whole c p hp).action.comp (factorGroup c).subtype

def parityEquiv (hf : c.b.full = false) : factorGroup c ≃* even c.I :=
  MulEquiv.subgroupCongr (by simp [factorGroup,hf])

/-- The restriction of an ordered label has a second Kronecker term
precisely for a positive-rank even group. -/
theorem stock_pair (hp : Ranked c p) (hq : Ranked c q) :
    finrank ℂ ((stock hp).IntertwiningMap (stock hq)) =
      (if p = q then 1 else 0) +
      (if c.b.full = false ∧ c.S.rank ≠ 0 ∧ p = q.swap then 1 else 0) := by
  by_cases h : c.b.full = false ∧ c.S.rank ≠ 0
  · have : Nonempty c.I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h.2)
    have he := even_pair (c.S.chart hp) (c.S.chart hq)
      (part p.1) (part p.2) (part q.1) (part q.2)
    simp only [part_eq,← Prod.ext_iff] at he
    rw [if_congr (show c.b.full = false ∧ c.S.rank ≠ 0 ∧ p = q.swap ↔ p = q.swap from
      ⟨fun hu ↦ hu.2.2, fun hu ↦ ⟨h.1,h.2,hu⟩⟩) rfl rfl]
    simp only [show p = q.swap ↔ p.1 = q.2 ∧ p.2 = q.1 from Prod.ext_iff]
    refine Eq.trans ?_ he
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom]
    exact mean_equiv (parityEquiv h.1).toEquiv (fun _ ↦ rfl)
  · have ht : factorGroup c = ⊤ := by
      cases hf : c.b.full with
      | true => simp [factorGroup,hf]
      | false =>
        have : IsEmpty c.I := Fintype.card_eq_zero_iff.mp (Classical.byContradiction fun hz ↦ h ⟨hf,hz⟩)
        simp [factorGroup,hf,even_empty]
    have he := label_pair (c.S.chart hp) (c.S.chart hq)
      (part p.1) (part p.2) (part q.1) (part q.2)
    simp only [part_eq,← Prod.ext_iff] at he
    have hh : ¬(c.b.full = false ∧ c.S.rank ≠ 0 ∧ p = q.swap) := fun hu ↦ h ⟨hu.1,hu.2.1⟩
    rw [ite_eq_right hh,add_zero]
    refine Eq.trans ?_ he
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom]
    exact mean_equiv ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv).toEquiv
      (fun _ ↦ rfl)

theorem stock_simple (hp : Ranked c p) (hn : ¬Split c p) : (stock hp).IsIrreducible := by
  apply simple_of_end
  rw [stock_pair,ite_eq_left rfl,ite_eq_right,add_zero]
  rintro ⟨hf,hm,he⟩
  have hd : p.1 = p.2 := congrArg Prod.fst he
  exact hn ⟨hf,hd,fun hz ↦ hm (by rw [← hp,← hd,hz,zero_add])⟩

theorem stock_pos (hp : Ranked c p) (hq : Ranked c q) :
    0 < finrank ℂ ((stock hp).IntertwiningMap (stock hq)) ↔ SameLabel c.b.full p q := by
  rw [stock_pair,SameLabel]
  have aux (r : Prop) [Decidable r] : (0 < if r then 1 else 0) ↔ r := by by_cases hr : r <;> simp [hr]
  by_cases h : c.S.rank = 0
  · have diag : q.1 = q.2 := by
      rw [Ranked,h, Nat.add_eq_zero_iff] at hq
      exact YoungDiagram.ext ((card_eq_zero.mp hq.1).trans (card_eq_zero.mp hq.2).symm)
    have he : q.swap = q := Prod.ext diag.symm diag
    cases hf : c.b.full <;> simp [h,same_unordered,he,aux]
  cases hf : c.b.full <;> simp [h,same_unordered,aux]

end BMSZ.Counting.Continuation
