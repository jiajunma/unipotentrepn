import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- The action of a simple fibre is a simple module. -/
theorem window_simple (N : Fibre R) (hs : N.Simple) :
    letI := windowAction N
    IsSimpleModule R N.V := by
  letI := windowAction N
  change IsSimpleModule R N.V
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨hs.1, ?_⟩
  intro x hx y
  obtain ⟨a, ha⟩ := StringOperator.simple_cyclic N.d hs.2 x hx y
  refine ⟨a, ?_⟩
  change N.d a x = y
  exact ha

end BMSZ.Counting.Continuation.AV.Packet
