import CombUnipotent.Annihilator.SeriesWindowTrace
import CombUnipotent.Annihilator.SeriesWindowSimple
import CombUnipotent.Annihilator.SeriesWindowTower

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- A nonzero intertwiner between simple fibres gives an equivalence. -/
theorem window_equivalent (L N : Fibre R) (hl : L.Simple) (hn : N.Simple) :
    letI := windowAction L
    letI := windowAction N
    ∀ f : L.V →ₗ[R] N.V, f ≠ 0 → AV.Equivalent L N := by
  letI := windowAction L
  letI := windowAction N
  intro f hf
  letI : IsSimpleModule R L.V := window_simple L hl
  letI : IsSimpleModule R N.V := window_simple N hn
  letI : IsScalarTower ℂ R L.V := window_tower L
  letI : IsScalarTower ℂ R N.V := window_tower N
  have hf' : Function.Bijective f :=
    LinearMap.bijective_of_ne_zero (f := f) hf
  have hf'' : Function.Bijective (f.restrictScalars ℂ) := hf'
  let e : L.V ≃ₗ[ℂ] N.V :=
    LinearEquiv.ofBijective (f.restrictScalars ℂ) hf''
  refine ⟨e, ?_⟩
  intro r v
  change f (L.d r v) = N.d r (f v)
  exact map_smul f r v

end BMSZ.Counting.Continuation.AV.Packet
