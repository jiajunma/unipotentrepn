import CombUnipotent.Analysis.IntegralCycleFamilyParabolicPoints

/-! # Support of the actual filtration lies in the noncompact Cartan summand -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {A : ClassicalGroup} {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {d : A.CoverData}
  {F : Layers A.V X}
  (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F)

include f in
theorem support_of_matrices (I : Ideal (Poly A.V))
    (h : ∀ x, Moment.point x ∈ Module.support (Poly A.V) F.Gr →
      ∀ p ∈ I, ev x p = 0) :
    Module.support (Poly A.V) F.Gr ⊆ PrimeSpectrum.zeroLocus (I : Set (Poly A.V)) := by
  have := f.good
  rw [Module.support_eq_zeroLocus,PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  obtain ⟨L,hL⟩ := PolynomialImage.symbol_linear f (A.native.paths_linear d.finite)
  exact fun p hp ↦ vanishing_radical (Module.finBasis ℂ (Module.End ℂ A.V))
    L hL p (fun x hx ↦ h x hx p hp)

open Fock.Schrodinger

theorem coefficients_zero {a : Coordinate A.V} (ha : a ∈ A.space.p.dualAnnihilator) :
    (A.native.paths d.finite).coeff a = 0 := by
  have hz : a.comp A.space.p.subtype = 0 := LinearMap.ext fun x ↦
    (Submodule.mem_dualAnnihilator a).mp ha _ x.prop
  change Fock.Schrodinger.coefficients A.space a = 0
  rw [Fock.Schrodinger.coefficients,LinearMap.comp_apply,traceMap,LinearMap.comp_apply]
  change (vectors A.space).equivFun.toLinearMap
    ((_ : Module.Dual ℂ A.space.p →ₗ[ℂ] A.space.p) (a.comp A.space.p.subtype)) = 0
  rw [hz,map_zero,map_zero]

include f

theorem coordinate_annihilates {a : Coordinate A.V} (ha : a ∈ A.space.p.dualAnnihilator) :
    MvPolynomial.X a ∈ Module.annihilator (Poly A.V) F.Gr := by
  obtain ⟨D,hD⟩ := f.differential
  have hv : F.act a = 0 := by
    rw [← hD,Moment.Differential.act]
    simp [coefficients_zero (d := d) ha]
  apply Module.mem_annihilator.mpr
  intro x
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  have h : F.shift a z = 0 := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change F.act a (z.val n) = 0
      rw [hv]
      rfl
  rw [F.X_smul,F.symbol_mk,h,map_zero]

/-- The symbols of the native noncompact directions already force the
entire complex support into the Cartan summand. -/
theorem supported_in_p {x : Module.End ℂ A.V}
    (hx : Moment.point x ∈ Module.support (Poly A.V) F.Gr) : x ∈ A.space.p := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := A.space.p),
    Submodule.mem_dualCoannihilator]
  intro a ha
  have he : ev x (MvPolynomial.X a) = 0 :=
    RingHom.mem_ker.mp
      (Module.annihilator_le_of_mem_support hx (coordinate_annihilates (d := d) f ha))
  simpa only [ev,MvPolynomial.eval_X] using he

theorem rank_support {xs : DualPart}
    (h : ∀ x, Moment.point x ∈ Module.support (Poly A.V) F.Gr → Below x xs) :
    Module.support (Poly A.V) F.Gr ⊆
      PrimeSpectrum.zeroLocus (output A.space xs : Set (Poly A.V)) :=
  support_of_matrices (d := d) f _
    (fun x hx _ hp ↦ hp x (supported_in_p (d := d) f hx) (h x hx))

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
