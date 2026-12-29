import CombUnipotent.AC.BundleFibre

/-! # The complex cycle and its positive monoid of actual bundles -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}

abbrev GroupOf (s : Cover G Q) (xs : DualPart) := Classes (orbitBundles s xs)

/-- First associate the algebraic bundle on the classical orbit.
Only then extend coefficients on its class. -/
def extend (hs : ClassicalCover s) (xs : DualPart) : KGroup s xs →+ GroupOf s xs :=
  (TensorProduct.mk ℤ ℂ (orbitBundles s xs).K 1).toAddMonoidHom.comp
    (classicalOrder hs xs).symm.toAddEquiv.toAddMonoidHom

theorem extend_pure (hs : ClassicalCover s) (xs : DualPart) (x : KGroup s xs) :
    extend hs xs x = (1 : ℂ) ⊗ₜ[ℤ] (classicalOrder hs xs).symm x := rfl

theorem actual_of_nonneg (hs : ClassicalCover s) {x : KGroup s xs} (hx : 0 ≤ x) :
    extend hs xs x ∈ Homogeneous.actual (orbitBundles s xs) := by
  refine ⟨(classicalOrder hs xs).symm x,?_,rfl⟩
  rw [← Fibres.nonneg,← map_zero (classicalOrder hs xs).symm]
  exact (map_le_map_iff (classicalOrder hs xs).symm).mpr hx

theorem extend_le (hs : ClassicalCover s) {x y : KGroup s xs} (h : x ≤ y) :
    (classOrder (orbitBundles s xs)).le (extend hs xs x) (extend hs xs y) := by
  rw [classOrder_iff,← map_sub]
  exact actual_of_nonneg hs (sub_nonneg.mpr h)

def cycle (hs : ClassicalCover s) (xs : DualPart) (v : G → M →+ M) : GroupOf s xs :=
  extend hs xs ((Mixed.classes s xs).value v)

theorem cycle_actual (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v) :
    cycle hs xs v ∈ Homogeneous.actual (orbitBundles s xs) :=
  actual_of_nonneg hs ((Mixed.classes s xs).positive hv)

theorem extend_generator (hs : ClassicalCover s) (A : Generator s xs) :
    extend hs xs ((Stabilizer.full s (orbitRanks Q xs)).bundle A) =
      pureBundle (orbitBundles s xs) (associatedBundle (classical_family _ hs) A) := by
  rw [extend_pure,classicalOrder_inverse]
  rfl

theorem ordinary_sum [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
    (hs : ClassicalCover s) (d : Compatible s v) (hr : Rational s (compactOp d)) (xs : DualPart) :
    extend hs xs (reducedClass d xs) =
      ∑ i, pureBundle (orbitBundles s xs) (ordinary hs d hr i) := by
  rw [Joint.reduced_eq d hr,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ extend_generator hs (Joint.generator d hr i)

theorem thin [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
    (hs : ClassicalCover s) (d : Compatible s v) (hr : Rational s (compactOp d))
    (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    cycle hs xs v = ∑ i, pureBundle (orbitBundles s xs) (ordinary hs d hr i) := by
  rw [cycle,Mixed.thin d (Mixed.reduced_valid d hr hi) hi]
  exact ordinary_sum hs d hr xs

end BMSZ.AC.Bundles
