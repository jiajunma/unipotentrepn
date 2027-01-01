import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowCommute

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- Jacobson density on a finite set of tuples. -/
theorem window_density (h : ∀ i j, i ≠ j → ∀ f : V i →ₗ[R] V j, f = 0)
    (s : Finset (∀ i, V i))
    (j : ι) :
    ∃ a : R, ∀ x ∈ s, a • x = Pi.single j (x j) := by
  classical
  let P : Module.End (Module.End R (∀ i, V i)) (∀ i, V i) :=
    { toFun := fun x => Pi.single j (x j)
      map_add' := by
        intro x y
        simpa using (LinearMap.single R V j).map_add (x j) (y j)
      map_smul' := by
        intro u x
        change Pi.single j (u x j) = u (Pi.single j (x j))
        exact window_commute h u x j }
  obtain ⟨a, ha⟩ := jacobson_density P s
  refine ⟨a, fun x hx => ?_⟩
  simpa [P] using (ha x hx).symm

end BMSZ.Counting.Continuation.AV.Packet
