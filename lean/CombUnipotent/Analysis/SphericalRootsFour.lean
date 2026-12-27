import CombUnipotent.Analysis.SphericalRootsProbe

/-! # Root, opposite, radial and compact paths at the identity -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}

namespace Probe
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Probe T X)

def conj (g : H) : Probe T X where
  f x := g * P.f x * g⁻¹
  cont := (continuous_const.mul P.cont).mul continuous_const
  zero := by rw [P.zero,mul_one,mul_inv_cancel]
  D := (ContinuousLinearMap.mulLeftRight ℝ B (T.ρ g) (T.ρ g⁻¹)).comp P.D
  deriv := by
    have he : T.ρ ∘ (fun x ↦ g * P.f x * g⁻¹) =
        (ContinuousLinearMap.mulLeftRight ℝ B (T.ρ g) (T.ρ g⁻¹)) ∘ (T.ρ ∘ P.f) := by
      funext x
      simp only [Function.comp_apply,ContinuousLinearMap.mulLeftRight_apply,map_mul]
    rw [he]
    exact ContinuousLinearMap.comp_hasStrictFDerivAt _ P.deriv

theorem tangent_conj (g : H) (x : X) :
    T.Φ ((P.conj g).tangent x) = T.ρ g * P.D x * T.ρ g⁻¹ := (P.conj g).tangent_spec _

theorem conjugate_inj (g : H) (h : Function.Injective P.D) :
    Function.Injective (P.conj g).tangent := by
  intro x y he
  have hu := congrArg T.Φ he
  rw [P.tangent_conj,P.tangent_conj] at hu
  have hh := congrArg (fun b ↦ T.ρ g⁻¹ * b * T.ρ g) hu
  apply h
  simp only [← mul_assoc] at hh
  rw [← map_mul,inv_mul_cancel,map_one,one_mul,one_mul,mul_assoc,mul_assoc,
    ← map_mul,inv_mul_cancel,map_one,mul_one,mul_one] at hh
  exact hh

end Probe

namespace RootPath
variable (U : RootPath V o)

def path : Probe T (Coord n) where
  f := V.proj ∘ U.u
  cont := V.continuous.comp U.cont
  zero := by rw [Function.comp_apply,U.zero,map_one]
  D := U.D
  deriv := U.deriv

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem injective : Function.Injective U.D := by
  intro x y he
  apply U.basis.injective
  funext i
  rw [← U.frame,← U.frame,he]

theorem tangential (x : Coord n) (i : R.Positive) :
    U.path.tangent x (.inl (.inl (.inl i))) = 0 :=
  U.path.chart_zero _ (fun y ↦ V.vanishes (U.observable.germ.mem y) i) x

theorem no_center (x : Coord n) (i : Fin m) :
    U.path.tangent x (.inl (.inr i)) = 0 :=
  U.path.chart_zero _ (fun y ↦ V.center (U.observable.germ.mem y) i) x

theorem no_radial (x : Coord n) (i : Fin R.rank) :
    U.path.tangent x (.inr i) = 0 :=
  U.path.chart_zero _ (fun y ↦ V.radial (U.observable.germ.mem y) i) x

end RootPath

namespace Adapted
variable (P : Adapted V J)

def angular : Probe T (Angular R m) where
  f := fun x ↦ P.arc.f x
  cont := continuous_subtypeVal.comp P.arc.cont
  zero := by rw [P.arc.zero,Subgroup.coe_one]
  D := fderiv ℝ (T.rep ∘ P.arc.f) 0
  deriv := (P.arc.smooth.contDiffAt).hasStrictFDerivAt
    (P.arc.smooth.differentiable one_ne_zero 0).hasFDerivAt one_ne_zero

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem angular_tangent (v : Angular R m) : P.angular.tangent v = right R m v := by
  change T.read (fderiv ℝ (T.rep ∘ P.arc.f) 0 v) = _
  rw [P.arc.deriv,T.read_apply]

def line : Probe T (Coord R.rank) where
  f := V.proj ∘ A.a
  cont := V.continuous.comp A.cont
  zero := P.directions.zero
  D := fderiv ℝ (T.ρ ∘ (V.proj ∘ A.a)) 0
  deriv := (P.radial.smooth.contDiffAt).hasStrictFDerivAt
    (P.radial.smooth.differentiable one_ne_zero 0).hasFDerivAt one_ne_zero

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem line_tangent (v : Coord R.rank) :
    P.line.tangent v = Polar.Tangent.axis R m v := by
  change T.read (fderiv ℝ (T.ρ ∘ (V.proj ∘ A.a)) 0 v) = _
  rw [P.radial.deriv,P.directions.zero,map_one,one_mul,T.read_apply]

end Adapted
end BMSZ.Analysis.Positive.ClassicalRoots
