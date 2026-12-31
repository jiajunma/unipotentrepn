import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]

/-- Disjoint matrix blocks force the two directions of the cell support test. -/
theorem block_selection_iff {C B : Type} (D₀ : Resolution G N) (W : C → FDRep ℂ G)
    (s : C → N) (d : C → B) (blocks : B → Set N) (a : B → Prop)
    (hd : ∀ i j n, n ∈ blocks i → n ∈ blocks j → i = j)
    (hs : ∀ c, s c ∈ blocks (d c))
    (ho : ∀ c n, D₀.mult (realize (W c)) n ≠ 0 → n ∈ blocks (d c)) :
    ∀ c n, D₀.mult (realize (W c)) n ≠ 0 →
      ((∃ b, a b ∧ s c ∈ blocks b) ↔ (∃ b, a b ∧ n ∈ blocks b)) := by
  intro c n hn
  constructor
  · rintro ⟨b, hab, hsb⟩
    have hbd : b = d c := hd b (d c) (s c) hsb (hs c)
    refine ⟨b, hab, ?_⟩
    rw [hbd]
    exact ho c n hn
  · rintro ⟨b, hab, hnb⟩
    have hbd : b = d c := hd b (d c) n hnb (ho c n hn)
    refine ⟨b, hab, ?_⟩
    rw [hbd]
    exact hs c

end BMSZ.Counting.Continuation.AV
