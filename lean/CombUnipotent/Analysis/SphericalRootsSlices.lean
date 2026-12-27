import CombUnipotent.Analysis.SphericalRootsPlacements

/-! # The remaining rank-one inputs for native Harish-Chandra bounds -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity ClassicalSpace Polar Polar.Lie Polar.Tangent
open scoped Matrix.Norms.Operator

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B} {A : Axis G R} {J : Subgroup G}

/-- Only one rank-one row model per simple root is needed. The unipotent
subgroup is supplied by the full contracting chart and a linear placement. -/
def Slices (J : Subgroup G) (E : Germ A o) (h : Monotone (w o (height R))) : Prop :=
  ∀ P : Simple R, ∃ (D : Block o P) (u : J)
    (hr : ∀ t, A.a t * u = (u : G) * A.a (P.reflect t)),
    Nonempty (Slice (D.factor E u hr h))

theorem Slices.simple {V : Realization A T} {U : RootPath V o}
    {h : Monotone (w o (height R))} (S : Slices J U.observable.germ h) :
    SimpleData V J U.observable.germ h := by
  intro P
  obtain ⟨D,u,hr,⟨d⟩⟩ := S P
  exact ⟨⟨D.factor U.observable.germ u hr h,d⟩,rfl,D.immersed U⟩

namespace Native
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace W} {M : C.MatrixModel G}
  (h : Matched C R) (hn : M.Native)

abbrev Rows := Slices M.compact (nativeGerm h hn) (sorted R)

def ofRows (S : Rows h hn) (hc : Components (M := M) h) : Setup M R :=
  ofSimple h hn S.simple hc

def ofConnectedRows [ConnectedSpace G] (S : Rows h hn) : Setup M R :=
  ofConnected h hn S.simple

end Native
end BMSZ.Analysis.Positive.ClassicalRoots
