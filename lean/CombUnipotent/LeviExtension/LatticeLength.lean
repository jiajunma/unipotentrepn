import CombUnipotent.LeviExtension.LatticeReflection
import CombUnipotent.LeviExtension.LatticePower

/-! # Finite length at the chosen parameter by comparing finitely many layers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

theorem transfer_acc {α β ι : Type} [PartialOrder α] [PartialOrder β] [Finite ι]
    (f : ι → α →o β) (sep : ∀ a b, a ≤ b → (∀ i, f i a = f i b) → a = b)
    (h : WellFounded ((· > ·) : β → _ → Prop)) : WellFounded ((· > ·) : α → _ → Prop) := by
  let : WellFoundedGT β := h
  suffices WellFoundedGT α from this
  apply wellFoundedGT_iff_monotone_chain_condition.mpr
  intro a
  choose N hN using fun i ↦ WellFoundedGT.monotone_chain_condition ((f i).comp a)
  obtain ⟨n,hn⟩ := (Set.finite_range N).bddAbove
  refine ⟨n,fun m hm ↦ sep _ _ (a.monotone hm) (fun i ↦ ?_)⟩
  have ni : N i ≤ n := hn (Set.mem_range_self i)
  exact (hN i n ni).symm.trans (hN i m (ni.trans hm))

variable (L : ParameterLattice M)

theorem length_at_power {n : ℕ} (ha : ∀ x, (L.z ^ n) x ∈ L.A)
    (hl : L.auxiliary.FiniteLength) : L.fibre.FiniteLength := by
  let f : Fin (n+1) → L.fibre.Parts →o L.auxiliary.Parts :=
    fun i ↦ ⟨L.layer i.val,L.layer_mono i.val⟩
  refine ⟨transfer_acc f (fun _ _ ↦ L.reflect_layers ha) hl.acc,?_⟩
  apply transfer_acc (fun i ↦ (f i).dual) _ hl.dcc
  intro a b le he
  exact (L.reflect_layers ha le (fun i ↦ (he i).symm)).symm

theorem length_of_pieces (h : L.Pieces) (hl : L.auxiliary.FiniteLength) :
    L.fibre.FiniteLength := by
  obtain ⟨n,ha⟩ := L.bounded_of_length h hl
  exact L.length_at_power ha hl

end ParameterLattice
end BMSZ.Theory.LeviExtension
