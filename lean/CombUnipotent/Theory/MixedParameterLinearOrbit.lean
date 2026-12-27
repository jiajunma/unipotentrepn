import CombUnipotent.Theory.MixedParameterLinearExistence

/-! # The common maximal orbit and the flag over each of its points -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {xs : DualPart}

/-- Maximal simultaneous ranks among endomorphisms lowering flags
of the given type. -/
def MaxRanks (T : Module.End ℂ V) (xs : DualPart) : Prop :=
  Nonempty (Lowered T xs) ∧
    ∀ U : Module.End ℂ V, Lowered U xs → ∀ i, powerRank U i ≤ powerRank T i

theorem max_iff (hs : xs.SortedGE) : MaxRanks T xs ↔ HasColumns T xs := by
  constructor
  · rintro ⟨⟨h⟩,b⟩
    obtain ⟨U,c⟩ := realize (V := V) hs h.size.symm
    exact fun i ↦ le_antisymm (h.rank i) ((c i).symm.le.trans (b U (kernels c) i))
  · exact fun t ↦ ⟨⟨kernels t⟩,fun _ h i ↦ (h.rank i).trans (t i).symm.le⟩

theorem max_orbit (hs : xs.SortedGE) (h : finrank ℂ V = xs.sum) :
    ∃ T : Module.End ℂ V, MaxRanks T xs ∧ HasColumns T xs ∧
      ∀ U : Module.End ℂ V, MaxRanks U xs ↔
        ∃ f : V ≃ₗ[ℂ] V, ∀ x, U (f x) = f (T x) := by
  obtain ⟨T,t⟩ := realize hs h
  exact ⟨T,(max_iff hs).mpr t,t,fun _ ↦ (max_iff hs).trans (Jordan.similar_iff t).symm⟩

theorem max_unique (hs : xs.SortedGE) (h : MaxRanks T xs) : Nonempty (Unique (Lowered T xs)) := by
  have t := (max_iff hs).mp h
  exact ⟨⟨⟨kernels t⟩,Lowered.unique t⟩⟩

end Segment

end BMSZ.Theory.MixedParameter
