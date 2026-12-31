import CombUnipotent.LeviExtension.PencilColumnLeft
import CombUnipotent.LeviExtension.PencilDoubleWitness
import CombUnipotent.LeviExtension.PencilShortSplit
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilStringRealization

/-! # The two bilinear evaluations recover both coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (u v : V)

/-- The two bilinear evaluations recover both coordinates. -/
theorem pencil_column_embedding (he : Q.ε = 1) (hu : Q.B u u = 0) (hv : Q.B v v = 0) (hp : Q.B u v = 1) : Function.Injective (fun x : ℂ × ℂ => x.1 • u + x.2 • v) := by
  intro x y hxy
  change x.1 • u + x.2 • v = y.1 • u + y.2 • v at hxy
  have hx := pencil_column_left Q u v he hu hv hp x.1 x.2
  have hy := pencil_column_left Q u v he hu hv hp y.1 y.2
  have h1 : x.1 = y.1 := by
    calc
      x.1 = Q.B v (x.1 • u + x.2 • v) := hx.1.symm
      _ = Q.B v (y.1 • u + y.2 • v) := congrArg (fun w => Q.B v w) hxy
      _ = y.1 := hy.1
  have h2 : x.2 = y.2 := by
    calc
      x.2 = Q.B u (x.1 • u + x.2 • v) := hx.2.symm
      _ = Q.B u (y.1 • u + y.2 • v) := congrArg (fun w => Q.B u w) hxy
      _ = y.2 := hy.2
  exact Prod.ext h1 h2

end BMSZ.Theory.LeviExtension.Effective
