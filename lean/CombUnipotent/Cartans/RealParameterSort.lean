import CombUnipotent.Cartans.RealMatrixPacketSimple

/-! # The compact-axis order in an arbitrary transported chamber -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

def earlier (a : Fin m → Fin n) (i : Fin m) := univ.filter fun j ↦ a j < a i

def position (a : Fin m → Fin n) (i : Fin m) : Fin m :=
  ⟨(earlier a i).card, by
    have h : earlier a i ⊂ univ := by
      refine ⟨subset_univ _,fun hh ↦ ?_⟩
      have hi := hh (mem_univ i)
      simp [earlier] at hi
    simpa using card_lt_card h⟩

theorem position_lt {a : Fin m → Fin n} {i j : Fin m} (h : a i < a j) :
    position a i < position a j := by
  change (earlier a i).card < (earlier a j).card
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hk).2).trans h⟩
  · intro he
    exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

def orderPerm {a : Fin m → Fin n} (ha : Function.Injective a) : Perm (Fin m) :=
  Equiv.ofBijective (position a) (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨by
    intro i j he
    apply ha
    by_contra h
    rcases lt_or_gt_of_ne h with hh|hh
    · exact (position_lt hh).ne he
    · exact (position_lt hh).ne he.symm,rfl⟩)

theorem order_iff {a : Fin m → Fin n} (ha : Function.Injective a) (i j : Fin m) :
    orderPerm ha i < orderPerm ha j ↔ a i < a j := by
  refine ⟨fun h ↦ ?_, position_lt⟩
  rcases lt_trichotomy (a i) (a j) with h'|h'|h'
  · exact h'
  · exact (lt_irrefl _ ((ha h') ▸ h : orderPerm ha j < orderPerm ha j)).elim
  · exact (not_lt.mpr (position_lt h').le h).elim

theorem reorder {a b : Fin m → Fin n} (ha : Function.Injective a) (hb : Function.Injective b)
    (p : Perm (Fin m)) (he : ∀ i, b (p i) = a i) :
    orderPerm hb * p = orderPerm ha := by
  ext i
  change (earlier b (p i)).card = (earlier a i).card
  symm
  apply Finset.card_bij (fun j _ ↦ p j)
  · intro j hj
    simpa [earlier,he] using hj
  · exact fun _ _ _ _ h ↦ p.injective h
  · intro j hj
    obtain ⟨k,rfl⟩ := p.surjective j
    exact ⟨k,by simpa [earlier,he] using hj,rfl⟩

end BMSZ.Counting.CartanB.Langlands.Chamber
