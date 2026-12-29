import CombUnipotent.Howe.WeylIntersection
import CombUnipotent.AC.ArcDerivative
import CombUnipotent.AC.CompactCurves

/-!
# Full invariants are central

For the positive grading every skew matrix occurs as a velocity.
Differentiating the full group equality therefore gives
commutation with all enveloping generators.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.AC.Symbols BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
open ClassicalSpace.PolarOrbit OrbitFibre
attribute [local instance 2000] LieRing.ofAssociativeRing

namespace CenterImage
open AC.Isometry
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}

variable [FiniteDimensional ℂ V]

theorem full_commutes {u : algebra P} (hu : u ∈ fullInvariants P) (x : matrixLie P) :
    Commute u (ι ℂ x) := by
  have hk : x.val ∈ (positive P).k :=
    (positive P).mem_k.mpr ⟨x.prop,LinearMap.ext fun y ↦ (positive P).theta_L x.val y⟩
  obtain ⟨c,hc,hv⟩ := AC.Boundary.curve_group hk
  let r (t : ℂ) : P.isometryGroup := ⟨(c t).val,(c t).prop.1⟩
  have hr : r 0 = 1 := Subtype.ext (congrArg (fun z : (positive P).complexK ↦ z.val) hc)
  have hi := AC.Boundary.inverse_curve hv hk.1
  have he : AC.Isometry.comm x u = 0 := by
    apply Fock.dual_ext
    intro φ
    have hd := twist_derivative (x := x) hr hv hi u φ
    have h (z : ℂ) : twist (r z) u = u := hu _
    simp only [h] at hd
    rw [map_zero]
    exact hd.unique (hasDerivAt_const (0 : ℂ) (φ u))
  exact (sub_eq_zero.mp he).symm

theorem full_central {u : algebra P} (hu : u ∈ fullInvariants P) (v : algebra P) :
    Commute u v := by
  have hv : v ∈ Algebra.adjoin ℂ (Set.range (ι ℂ (L := matrixLie P))) := by
    rw [AV.enveloping_generated]
    trivial
  induction hv using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨x,rfl⟩ := h; exact full_commutes hu x
  | algebraMap c => exact (Algebra.commutes c u).symm
  | add _ _ _ _ h k => exact h.add_right k
  | mul _ _ _ _ h k => exact h.mul_right k

end CenterImage

end BMSZ.Howe
