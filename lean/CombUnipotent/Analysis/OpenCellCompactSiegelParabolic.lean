import CombUnipotent.Analysis.OpenCellCompactSiegelContinuity

/-! # The actual upper triangular matrix group in hyperbolic coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

def form (x y : U × U) := ⟪y.1,x.2⟫_ℝ + D.sign * ⟪y.2,x.1⟫_ℝ

def extra (i : I) (x : U × U) := (D.a i x.1,D.dual i x.2)

def preserving (T : (U × U) →L[ℝ] (U × U)) : Prop :=
  (∀ x y, D.form (T x) (T y) = D.form x y) ∧
  (∀ i x, T (D.extra i x) = D.extra i (T x)) ∧ ∀ x, (T (x,0)).2 = 0

/-- The matrix image is exactly the stabilizer of the first summand.
The defining matrix map is proper onto the ambient matrix algebra. -/
structure Parabolic (P : Type*) [Group P] [TopologicalSpace P] where
  T : P →* ((U × U) →L[ℝ] (U × U))
  proper : IsProperMap T
  image : ∀ M, M ∈ Set.range T ↔ D.preserving M

namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)

theorem preserves (p : P) : D.preserving (S.T p) :=
  (S.image _).mp (Set.mem_range_self _)

def top (p : P) := (fst ℝ U U).comp ((S.T p).comp (inl ℝ U U))
def off (p : P) := (fst ℝ U U).comp ((S.T p).comp (inr ℝ U U))
def low (p : P) := (snd ℝ U U).comp ((S.T p).comp (inr ℝ U U))

theorem first (p : P) (x : U) : S.T p (x,0) = (S.top p x,0) :=
  Prod.ext rfl ((S.preserves p).2.2 x)

theorem second (p : P) (x : U) : S.T p (0,x) = (S.off p x,S.low p x) := rfl

theorem pair (p : P) (x y : U) :
    S.T p (x,y) = (S.top p x + S.off p y,S.low p y) := by
  rw [show (x,y) = (x,(0:U)) + ((0:U),y) by simp,map_add,S.first,S.second]
  simp

theorem top_mul (p q : P) : S.top (p*q) = S.top p*S.top q := by
  apply ContinuousLinearMap.ext
  intro x
  have h := S.first (p*q) x
  rw [map_mul,mul_def,comp_apply,S.first q,S.first p] at h
  exact (Prod.mk.inj h.symm).1

theorem top_one : S.top 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h := S.first 1 x
  rw [map_one] at h
  exact congrArg Prod.fst h.symm

theorem top_continuous : Continuous S.top := by
  have h := S.proper.continuous
  unfold top
  exact (continuous_const (y := fst ℝ U U)).clm_comp
    (h.clm_comp (continuous_const (y := inl ℝ U U)))

theorem off_continuous : Continuous S.off := by
  have h := S.proper.continuous
  unfold off
  exact (continuous_const (y := fst ℝ U U)).clm_comp
    (h.clm_comp (continuous_const (y := inr ℝ U U)))

theorem top_mem (p : P) : S.top p ∈ D.levi := by
  intro i
  apply ContinuousLinearMap.ext
  intro x
  have h := (S.preserves p).2.1 i (x,0)
  rw [S.first,extra,extra,map_zero,S.first] at h
  exact congrArg Prod.fst h
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
