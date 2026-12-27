import CombUnipotent.Analysis.IntegralLeviVelocity

/-! # Jacobi's formula on invariant subspaces and the row quotients -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable {G H : Type*} [Group G] [Group H] {s : Cover G C} {t : Cover H D}
  {γ : RootType} {w z : Signs} {η : G →* ℂ} {ν : H →* ℂ} {χ : G → ℂ} {E : ILS}
  {k : ℂ → G}

namespace Curve
variable (h : Curve s x p k) (hp : p ∈ Infinitesimal.central C x)
include h hp

theorem grade (a : ℂ) :
    UnitDerivative (fun z ↦ gradeDet C (s.rep (k z)) a) (tr p (C.S.eigenspace a)) :=
  h.det (stable_grade (mem_central.mp hp).1 a) (fun z ↦ (h.central z).stable_grade _)

theorem band_deriv (n : ℕ) (a : ℂ) :
    UnitDerivative (fun z ↦ band C x (s.rep (k z)) n a) (tr p (C.kernelEnd x n a)) :=
  h.det (stable_end hp n a) (fun z ↦ (h.central z).stable_end _ _)

theorem row_deriv (n : ℕ) (a : ℂ) :
    UnitDerivative (fun z ↦ row C x (s.rep (k z)) n a) (rowTrace C x p n a) :=
  (h.band_deriv hp n a).div (h.band_deriv hp (n+1) a)

theorem read_deriv (r : Reading s x E η χ) :
    UnitDerivative (fun z ↦ ∏ n ∈ r.support,
      (row C x (s.rep (k z)) n 1 ^ r.power n 1 * row C x (s.rep (k z)) n (-1) ^
        r.power n (-1))) (∑ n ∈ r.support, rowWeight r p n) :=
  UnitDerivative.prod _ (fun n _ ↦ ((h.row_deriv hp n 1).intPow (r.power n 1)).mul
    ((h.row_deriv hp n (-1)).intPow (r.power n (-1))))

end Curve

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
