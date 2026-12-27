import CombUnipotent.Analysis.PositivePeterSeparation
import CombUnipotent.Analysis.SphericalRootsExtension

/-! # Peter--Weyl for the full inverse image of the classical maximal compact -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open OpenCell RootDensity
variable {G H : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : ClassicalSpace V} {M : A.MatrixModel H} {a : Signature}
  (D : Extension G M a)

theorem separates : (Kernels.algebra (K := D.K)).SeparatesPoints := by
  have := D.compact
  exact Kernels.separates_compact D.K

theorem dense_kernels : Dense (Kernels.algebra (K := D.K) : Set C(D.K,ℂ)) := by
  have := D.compact
  exact Kernels.dense_compact D.K

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
