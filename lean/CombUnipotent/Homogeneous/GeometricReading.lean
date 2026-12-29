import CombUnipotent.Homogeneous.Proposition410

/-! # Reading the full cycle by the stabilizer comparison of Section 10 -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

variable (hb : Realizes C b) {u : FixedData C b xs}

open Stabilizer

abbrev fixedClass (hb : Realizes C b) (xs : DualPart) :=
  dataClass (dataCover_classical C b) hb xs

theorem fixedClass_read (hu : ∀ z, 0 ≤ u z) :
    readsIntegral (O := orbitRanks C xs) (dataCover_classical C b) b (SquareRoot.root C b)
      (fixedClass hb xs u) (fixedMarks hb xs u) := by
  let J := (orbitRanks_placed C xs).index (dataCover C b)
  let L := classicalOrder (dataCover_classical C b) xs
  let A := paired (dataCover C b) (orbitRanks C xs) b (SquareRoot.root C b)
  have hs (z : fixedPoints C b xs) :
      (L (fixedClass hb xs (Finsupp.single z 1)),fixedMarks hb xs (Finsupp.single z 1)) ∈ A := by
    obtain ⟨e,rfl⟩ := (classicalDatum (dataCover_classical C b) hb xs).surjective z
    change (classicalOrder _ xs (dataClass _ hb xs _),dataMarks _ hb xs _ _) ∈ A
    rw [dataClass_single,dataMarks_single]
    exact paired_line hb J (dataCover_correction C b) e
  change (L (fixedClass hb xs u),fixedMarks hb xs u) ∈ A
  have he : u = ∑ z ∈ u.support, u z • Finsupp.single z (1 : ℤ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single u).symm
  let R := (L.toAddEquiv.toAddMonoidHom.comp
    (fixedClass hb xs).toAddMonoidHom).prod (fixedMarks hb xs).toAddMonoidHom
  change R u ∈ A
  rw [he,map_sum]
  apply AddSubmonoid.sum_mem
  intro z _
  rw [map_zsmul]
  have ht := A.nsmul_mem (hs z) (u z).toNat
  rwa [← natCast_zsmul,Int.toNat_of_nonneg (hu z)] at ht

theorem fixedValue_read (hu : ∀ z, 0 ≤ u z) :
    readsCycle (O := orbitRanks C xs) (dataCover_classical C b) b (SquareRoot.root C b)
      (fixedValue C b xs u) (fixedMarks hb xs u) := by
  rw [fixedValue,dataValue_eq (dataCover_classical C b) hb]
  exact readsIntegral.complex _ (fixedClass_read hb hu)

end BMSZ.Homogeneous
