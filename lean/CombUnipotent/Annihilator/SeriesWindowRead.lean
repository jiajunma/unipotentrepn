import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- Read the projection at the origin of a single coordinate. -/
theorem window_read (a : R) (i j : ι) (v : V i)
    (he : a • (Pi.single i v : ∀ k, V k) = Pi.single j ((Pi.single i v : ∀ k, V k) j)) :
    a • v = if i = j then v else 0 := by
  classical
  have h := congrFun he i
  by_cases hij : i = j
  · subst j
    simpa [Pi.smul_apply] using h
  · simpa [hij, Pi.smul_apply, Pi.single_eq_of_ne] using h

end BMSZ.Counting.Continuation.AV.Packet
