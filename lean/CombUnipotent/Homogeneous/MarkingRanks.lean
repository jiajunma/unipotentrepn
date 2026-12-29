import CombUnipotent.Homogeneous.BundleMarking

/-! # The underlying orbit cycle and the rank of the bundle at every point -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open BMSZ.Orbit.MYD _root_.ILS
open scoped TensorProduct

variable {η : G →* ℂ} (J : Indexed s O) (hc : Correction s η)

variable {x : (familyBundles s O).K} {v : Classes (familyBundles s O)} {m : MarkedCycle}

include J in
theorem integral_forget (h : readsIntegral hs b η x m) :
    Finsupp.mapDomain Subtype.val ((familyBundles s O).weak x) = MYD.forget m := by
  rw [← fibreOrder_rank (classical_family O hs)]
  exact Stabilizer.paired_weak J h

def rankMap (O : OrbitRanks V xs) :
    (O.points →₀ ℤ) →ₗ[ℤ] SYD.Cycle :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val

include J in
theorem cycle_forget (h : readsCycle hs b η v m) :
    (rankMap O).baseChange ℂ (complexRank (familyBundles s O) v) =
      (1 : ℂ) ⊗ₜ[ℤ] MYD.forget m := by
  obtain ⟨a,ha,he⟩ := h
  rw [← fibreComplex_rank (classical_family O hs),← he,complexRank,
    LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
  exact congrArg (fun z ↦ (1 : ℂ) ⊗ₜ[ℤ] z) (Stabilizer.paired_weak J ha)

theorem label_rank (z : admissiblePoints s O) :
    complexRank (familyBundles s O) z.val =
      (1 : ℂ) ⊗ₜ[ℤ] Finsupp.single (baseOrbit hs hb J z) (1 : ℤ) := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (datumEquiv hs J.slice hb).surjective z
  rw [baseOrbit_datum,datumEquiv_val]
  change complexRank _ ((1 : ℂ) ⊗ₜ[ℤ] (familyBundles s O).bundle (orbitLine hs e)) = _
  rw [complexRank,LinearMap.baseChange_tmul,orbitLine_weak]

theorem cycle_label (z : admissiblePoints s O) :
    readsCycle hs b η z.val (Finsupp.single (label hs hb J hc z) 1) := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (datumEquiv hs J.slice hb).surjective z
  rw [label_datum,datumEquiv_val]
  exact ⟨_,paired_line hb J hc ⟨i,e⟩,(orbitLine_complex hs e).symm⟩

end BMSZ.Homogeneous
