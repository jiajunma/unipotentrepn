import CombUnipotent.Analysis.OpenCellCompactCoordinatesSum

/-! # Pointwise stabilizer of the opposite summand -/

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

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem lower (t : R.G) (ht : ∀ u, T t (u,0) = (u,0)) (v : D') :
    (T t (0,v)).1 = 0 := by
  apply W.nondeg
  intro u
  have h := W.preserve t (0,v) (u,0)
  have hd (x : D') : W.d x 0 = 0 := by
    obtain ⟨x,rfl⟩ := C'.e.surjective x
    simpa using a.target x 0
  have hu : W.u 0 u = 0 := by
    obtain ⟨u,rfl⟩ := C.e.surjective u
    simpa using a.source 0 u
  rw [ht] at h
  simpa [hd,hu] using h

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem lift_fixed (t : R.G) (ht : ∀ u, T t (u,0) = (u,0)) :
    ∃ h, ∀ u v, T t (u,v) = (u,B₀ h v) := by
  let r : Module.End ℝ D' := (LinearMap.snd ℝ D D').comp
    ((T t).toLinearMap.comp (LinearMap.inr ℝ D D'))
  have hr (v : D') : T t (0,v) = (0,r v) := Prod.ext (a.lower t ht v) rfl
  have hi : Function.Injective r := by
    intro x y he
    have e : T t (0,x) = T t (0,y) := by rw [hr,hr,he]
    have h := congrArg (T t⁻¹) e
    change (T t⁻¹*T t) (0,x) = (T t⁻¹*T t) (0,y) at h
    rw [← map_mul,inv_mul_cancel,map_one] at h
    exact (Prod.mk.inj h).2
  have hm (j : I) (x : D') : r (W.b j x) = W.b j (r x) := by
    have h := W.commute j t (0,x)
    simp only [map_zero,hr] at h
    exact (Prod.mk.inj h).2
  have hd (x y : D') : W.d (r x) (r y) = W.d x y := by
    have h := W.preserve t (0,x) (0,y)
    rw [hr,hr] at h
    exact sub_left_injective h
  let l := LinearEquiv.ofBijective r ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨h,he⟩ := C'.full a.right l hm hd
  refine ⟨h,fun u v ↦ ?_⟩
  rw [show (u,v) = (u,(0:D')) + ((0:D),v) by simp,map_add,ht,hr,he]
  simp [l]
  rfl

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
