import CombUnipotent.Homogeneous.ClassicalClasses

/-! # Transport of homomorphisms to the algebraic bundle groups -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : Cover H P} {ys : DualPart}
open scoped TensorProduct

variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs)

/-- Change presentations in the source and target of the geometric lift.
The target carries the inverse vacuum. -/
def transfer : (orbitBundles s ys).K →+ (orbitBundles (dualCover t) xs).K :=
  (classicalOrder (dual_classical ht) xs).symm.toAddEquiv.toAddMonoidHom.comp
    (L.comp (classicalOrder hs ys).toAddEquiv.toAddMonoidHom)

theorem transfer_at (a : (orbitBundles s ys).K) :
    classicalOrder (dual_classical ht) xs (transfer hs ht L a) =
      L (classicalOrder hs ys a) := (classicalOrder _ _).apply_symm_apply _

theorem transfer_mono (h : Monotone L) : Monotone (transfer hs ht L) :=
  fun _ _ hab ↦ (map_le_map_iff (classicalOrder (dual_classical ht) xs).symm).mpr
    (h ((map_le_map_iff (classicalOrder hs ys)).mpr hab))

theorem transfer_positive (h : Monotone L) {x : (orbitBundles s ys).K}
    (hx : x ∈ (orbitBundles s ys).effective) :
    transfer hs ht L x ∈ (orbitBundles (dualCover t) xs).effective := by
  rw [← Fibres.nonneg,← map_zero (transfer hs ht L)]
  exact transfer_mono hs ht L h ((Fibres.nonneg _).mpr hx)

theorem transfer_formula {x : AC.KGroup s ys} {y : AC.KGroup (dualCover t) xs} :
    transfer hs ht L ((classicalOrder hs ys).symm x) =
      (classicalOrder (dual_classical ht) xs).symm y ↔ L x = y := by
  change (classicalOrder (dual_classical ht) xs).symm
    (L (classicalOrder hs ys ((classicalOrder hs ys).symm x))) = _ ↔ _
  rw [(classicalOrder hs ys).apply_symm_apply]
  exact (classicalOrder (dual_classical ht) xs).symm.injective.eq_iff

def transferComplex :
    Classes (orbitBundles s ys) →ₗ[ℂ] Classes (orbitBundles (dualCover t) xs) :=
  (transfer hs ht L).toIntLinearMap.baseChange ℂ

theorem transferComplex_tmul (a : ℂ) (x : (orbitBundles s ys).K) :
    transferComplex hs ht L (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] transfer hs ht L x :=
  LinearMap.baseChange_tmul (transfer hs ht L).toIntLinearMap a x

theorem transferComplex_actual (h : Monotone L) {x : Classes (orbitBundles s ys)}
    (hx : x ∈ actual (orbitBundles s ys)) :
    transferComplex hs ht L x ∈ actual (orbitBundles (dualCover t) xs) := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨_,transfer_positive hs ht L h hx,(transferComplex_tmul _ _ _ _ _).symm⟩

theorem transferComplex_order (h : Monotone L) {x y : Classes (orbitBundles s ys)}
    (hxy : (classOrder (orbitBundles s ys)).le x y) :
    (classOrder (orbitBundles (dualCover t) xs)).le
      (transferComplex hs ht L x) (transferComplex hs ht L y) := by
  rw [classOrder_iff,← map_sub]
  exact transferComplex_actual hs ht L h hxy

end BMSZ.Homogeneous
