import CombUnipotent.Cartans.RealParameterDoubleSpan

/-! # Restricting the double cell filtration to a generated span -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation JInduction Relation
variable {G H W J C : Type} [Group G] [Group H] [AddCommGroup W] [Module ℂ W]
  {r : J → H × G} {π : Representation ℂ (H × G) W} {I : C → Type}
  {Q : C → FDRep ℂ (H × G)} {c : Basis (Σ z, I z) ℂ W}
  {d : ∀ z, Basis (I z) ℂ (Q z).V}

namespace Grouped

variable (D : Grouped r π Q c d)

def vertex (z : C) : Σ z, I z := ⟨z,D.anchor z⟩

def after (k : Σ z, I z) (z : C) : Prop := reach π c k (D.vertex z)

theorem after_iff (k l : Σ z, I z) : D.after k l.1 ↔ reach π c k l := by
  have h : l ∈ cell π c (D.vertex l.1) := (D.partition _ _).mpr rfl
  exact ⟨fun p ↦ ReflTransGen.trans p h.1,fun p ↦ p.trans h.2⟩

theorem range (k : Σ z, I z) :
    right (lhs π) (rhs π) c k = Set.range (keep I (D.after k)) := by
  ext l
  rw [kept_iff,D.after_iff]
  exact mixed π k l

theorem stable (k : Σ z, I z) (g : H × G) :
    ∀ x ∈ basal c (right (lhs π) (rhs π) c k), π g x ∈ basal c (right (lhs π) (rhs π) c k) := by
  apply basis_stable
  intro i hi j hj
  exact (mixed π k j).mpr (((mixed π k i).mp hi).tail ⟨g,hj⟩)

abbrev onRight (Q : C → FDRep ℂ (H × G)) := pulled (MonoidHom.inr H G) Q

variable [Finite G] [Finite H] [∀ z, Fintype (I z)]
  (hr : Subgroup.closure (Set.range r) = ⊤)

def filtration (k : Σ z, I z) :
    ByCells (highest (lhs π) (rhs π) c k)
      (fun z : {z // D.after k z} ↦ onRight Q z.val) :=
  pull (MonoidHom.inr H G)
    (D.cut hr (D.after k) (subselected _ (D.range k) (stable k)))

variable [FiniteDimensional ℂ W] [Fintype C] {N : Type} [Fintype N] (S : Resolution G N)

include hr in
theorem occurs {k : Σ z, I z} {n : N} (h : S.mult (highest (lhs π) (rhs π) c k) n ≠ 0) :
    ∃ z, D.after k z ∧ S.mult (realize (onRight Q z)) n ≠ 0 := by
  rw [(D.filtration hr k).mult S] at h
  by_contra! hn
  exact h (Finset.sum_eq_zero fun z _ ↦ hn z.val z.property)

end Grouped

end BMSZ.Counting.Continuation.Wall
