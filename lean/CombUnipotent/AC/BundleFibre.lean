import CombUnipotent.AC.MixedClass
import CombUnipotent.Homogeneous.TransferGenerators

/-! # The bundle over an orbit obtained from the actual module fibres -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
  (hs : ClassicalCover s) (d : Compatible s v) (hr : Rational s (compactOp d))
  (i : (orbitRanks Q xs).points)

/-- The frames of this bundle come from the algebraic quotient of the
classical group. Its base representation is the ordinary module fibre. -/
def ordinary : onOrbit s xs :=
  associatedBundle (classical_family (orbitRanks Q xs) hs) (Joint.generator d hr i)

theorem ordinary_fibre :
    (ordinary hs d hr i).fibre (classical_family (orbitRanks Q xs) hs) = Joint.generator d hr i :=
  associated_fibre _ _

abbrev cosets (s : Cover G Q) (i : (orbitRanks Q xs).points) :=
  G ⧸ Stabilizer.groupAt s (orbitRanks Q xs) i

theorem back (s : Cover G Q) (i : (orbitRanks Q xs).points) (y : cosets s i) :
    (s.rep (representative y)⁻¹).conj (orbitEquiv s (orbitRanks Q xs) i y).val =
      (orbitRanks Q xs).matrix i := by
  have h := orbitEquiv_mk s (orbitRanks Q xs) i (representative y)
  rw [coset_rep] at h
  rw [h,map_inv]
  exact (s.rep _).conj.symm_apply_apply _

/-- Identification of the actual fibre with the coordinates of the
associated bundle at every point, including points on other components. -/
def trivialize (y : cosets s i) :
    Fibre M (orbitEquiv s (orbitRanks Q xs) i y).val ≃ₗ[ℂ] (Joint.generator d hr i).space :=
  have := finite_fibre M ((orbitRanks Q xs).matrix i)
  (LinearEquiv.ofBijective (across d (back s i y))
    (Joint.across_bijective d (back s i y))).trans (Stabilizer.coords _)

theorem trivialize_action (g : G) (y : cosets s i) (x : M) :
    trivialize d hr i (g • y) (Joint.project M _ (v g x)) =
      (ordinary hs d hr i).action.act g y (trivialize d hr i y (Joint.project M _ x)) := by
  have := finite_fibre M ((orbitRanks Q xs).matrix i)
  let e := Stabilizer.coords (Fibre M ((orbitRanks Q xs).matrix i))
  change e (Joint.project M _ (v (representative (g • y))⁻¹ (v g x))) =
    e (Stabilizer.representation d i (factor g y)
      (e.symm (e (Joint.project M _ (v (representative y)⁻¹ x)))))
  rw [e.symm_apply_apply,← d.mul]
  change _ = e (Joint.project M _ (v (factor g y).val (v (representative y)⁻¹ x)))
  rw [← d.mul]
  simp only [factor,mul_assoc,mul_inv_cancel,mul_one]

end BMSZ.AC.Bundles
