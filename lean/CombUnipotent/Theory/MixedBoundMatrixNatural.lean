import CombUnipotent.Theory.MixedBoundMatrixTrace

/-! # The PBW filtration and its defining representation -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing


def PBW : Filtered R := transport (envelope (realLie v.cover)) v.iso

def defining : R →ₐ[ℂ] End ℂ S.V :=
  (LinearMap.toMatrixAlgEquiv S.space.polarBasis).symm.toAlgHom.comp
    ((GoodOscillator.extend (realLie v.cover).incl).comp v.iso.toAlgHom)

def liftReal (x : real S.space) : R := v.element (tangentMatrix v.cover x)

theorem lift_mem (x : real S.space) : liftReal v x ∈ (PBW v).V := by
  refine ⟨inclusion _ (tangentMatrix v.cover x),?_,rfl⟩
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self _))

theorem defining_lift (x : real S.space) : defining v (liftReal v x) = x.val := by
  rw [defining,liftReal,Realization.element,AlgHom.comp_apply,AlgHom.comp_apply]
  change (matrices S.space).symm ((GoodOscillator.extend (realLie v.cover).incl)
    (v.iso (v.iso.symm _))) = _
  rw [AlgEquiv.apply_symm_apply,extend_inclusion]
  exact (matrices S.space).symm_apply_apply _

theorem full_lie : S.space.g ≤ (PBW v).V.map (defining v).toLinearMap := by
  apply real_span
  intro x hx
  exact ⟨_,lift_mem v ⟨x,hx⟩,defining_lift v ⟨x,hx⟩⟩

def symbol (a : Coordinate (PBW v).V) : Coordinate S.V :=
  (LinearMap.trace ℂ S.V).comp
    (LinearMap.mulLeft ℂ (defining v ((coordinates (PBW v)).choose a).val))

theorem symbol_full (c : Coordinate S.V) :
    ∃ a, ∀ x ∈ S.space.g, symbol v a x = c x := by
  obtain ⟨y,hy,hc⟩ := trace_dual S.space c
  obtain ⟨z,hz,rfl⟩ := full_lie v hy
  obtain ⟨a,ha⟩ := (coordinates (PBW v)).choose_spec ⟨z,hz⟩
  refine ⟨a,fun x hx ↦ ?_⟩
  rw [symbol,ha]
  exact hc x hx

end BMSZ.Theory.MixedBound
