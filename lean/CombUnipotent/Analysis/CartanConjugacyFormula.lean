import CombUnipotent.Analysis.CartanConjugacyKAK

/-!
# Matrix-coordinate integration without a decomposition input
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed.Angular

open RootDensity Real ClassicalSpace Set MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {A : H.Angular M X}
  [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  [FiniteDimensional ℝ B]

def haar (D : A.Data B) (hf : R.Fits C) (hn : M.Native)
    (dg : Measure G) [dg.IsHaarMeasure] : Symplectic.Formula R (M.coord R hf) dg :=
  formula D hf hn (H.decomposes M hf) dg

end BMSZ.Analysis.Polar.Seed.Angular
