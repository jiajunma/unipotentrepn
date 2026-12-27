import CombUnipotent.Analysis.OpenCellCompactMetaplecticEmbedding

/-! # Preserving the determinant of the positive grade -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum
open ContinuousLinearMap

theorem orthogonal (x : D') : ∃ (y : D) (z : D'),
    (∀ t, ⟪z,p.j t⟫_ℝ = 0) ∧ x = p.j y + z := by
  let y := adjoint p.j.toContinuousLinearMap x
  refine ⟨y,x - p.j y,fun t ↦ ?_,(add_sub_cancel ..).symm⟩
  rw [inner_sub_left,p.j.inner_map_map]
  exact sub_eq_zero.mpr (adjoint_inner_left p.j.toContinuousLinearMap t x).symm

theorem compact_middle {g : A.G} {t : U.G} (hu : p.Acts g t) (hg : g ∈ A.native.K) : t ∈ U.native.K := by
  have h := (C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) p.metric₁ g).mp hg
  apply (C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) p.metric₂ _).mpr
  intro x y
  obtain ⟨u,v,hv,rfl⟩ := p.orthogonal x
  obtain ⟨w,z,hz,rfl⟩ := p.orthogonal y
  have h' (u) : ⟪p.j u,z⟫_ℝ = 0 := (real_inner_comm _ _).trans (hz u)
  simp only [map_add,hu.action,hu.split v hv,hu.split z hz,inner_add_left,
    inner_add_right,p.j.inner_map_map,h,hv,h']

theorem difference {g : A.G} {t : U.G} (hu : p.Acts g t) (x : U.V) :
    ∃ y : A.V, p.intoMiddle y = (show U.V from (U.native.defining.data.rep t).val x) - x := by
  obtain ⟨u,v,hv,he⟩ := p.orthogonal (C'.e x)
  refine ⟨C.e.symm (A₀ g u - u),C'.e.injective ?_⟩
  erw [p.intoMiddle_apply,C.e.apply_symm_apply,map_sub,map_sub,← C'.action,he,
    map_add,hu.action,hu.split v hv,add_sub_add_right_eq_sub]

theorem difference_positive {g : A.G} {t : U.G} (hu : p.Acts g t) (x : U.V) :
    ∃ y : A.V, p.intoMiddle y = positive U.space (U.native.defining.data.rep t) x - x := by
  obtain ⟨y,hy⟩ := p.difference hu (plus U.space x)
  refine ⟨y,?_⟩
  erw [hy,pos_apply]
  conv_rhs => rhs; rw [← plus_add_minus U.space x]
  erw [add_sub_add_right_eq_sub]
  rfl

theorem grade_det {g : A.G} {t : U.G} (hu : p.Acts g t) :
    gradeDet U.native.defining t = gradeDet A.native.defining g := by
  let i := p.intoMiddle
  let a := positive A.space (A.native.defining.data.rep g)
  let b := positive U.space (U.native.defining.data.rep t)
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective i
    (LinearMap.ker_eq_bot.mpr p.intoMiddle_injective)
  have h (x : A.V) : l (i x) = x := DFunLike.congr_fun hl x
  let f := l.comp (b - 1)
  have h₁ : b = 1 + i.comp f := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := p.difference_positive hu x
    change b x = x + i (l (b x - x))
    rw [← show i y = b x - x from hy,h,show i y = b x - x from hy,add_sub_cancel]
  have h₂ : a = 1 + f.comp i := by
    apply LinearMap.ext
    intro x
    change a x = x + l (b (i x) - i x)
    rw [show b (i x) = i (a x) from p.intoMiddle_positive hu x,map_sub,h,h,add_sub_cancel]
  change LinearMap.det b = LinearMap.det a
  rw [h₁,h₂,OpenCell.Compact.Wallach.sylvester]


end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
