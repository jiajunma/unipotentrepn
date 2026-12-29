import CombUnipotent.Homogeneous.MarkingComplex

/-! # Marked readings of integral and complex bundle classes -/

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

/-- The reading of an integral bundle class with all multiplicities retained. -/
def readsIntegral (b : Analysis.Kind) (η : G →* ℂ) (x : (familyBundles s O).K)
    (m : MarkedCycle) : Prop :=
  (fibreOrder (classical_family O hs) x,m) ∈ Stabilizer.paired s O b η

/-- The reading of a sum of actual admissible classes in the complex group. -/
def readsCycle (b : Analysis.Kind) (η : G →* ℂ) (z : Classes (familyBundles s O))
    (m : MarkedCycle) : Prop :=
  ∃ a : (Stabilizer.full s O).K, (a,m) ∈ Stabilizer.paired s O b η ∧
    (1 : ℂ) ⊗ₜ[ℤ] a = fibreComplex (classical_family O hs) z

variable {x y : (familyBundles s O).K} {v w : Classes (familyBundles s O)}
  {m n : MarkedCycle}

theorem readsIntegral.complex (h : readsIntegral hs b η x m) :
    readsCycle hs b η ((1 : ℂ) ⊗ₜ[ℤ] x) m :=
  ⟨_,h,(fibreComplex_tmul _ _ _).symm⟩

include hb J hc

theorem integral_marks_iff (h : readsIntegral hs b η x m) (g : readsIntegral hs b η y n) :
    x = y ↔ m = n :=
  (fibreOrder (classical_family O hs)).injective.eq_iff.symm.trans
    (Stabilizer.paired_iff J hb hc h g)

theorem cycle_marks_iff (h : readsCycle hs b η v m) (g : readsCycle hs b η w n) :
    v = w ↔ m = n := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨c,hc',ec⟩ := g
  rw [← (fibreComplex (classical_family O hs)).injective.eq_iff,← ea,← ec]
  exact paired_complex_iff hb J hc ha hc'

theorem integral_reading :
    x ∈ orbitCone s O ↔ ∃! m, readsIntegral hs b η x m := by
  rw [orbitCone_iff hs hb J.slice]
  refine ⟨fun hx ↦ paired_existsUnique hb J hc hx,?_⟩
  rintro ⟨_,hm,_⟩
  exact Stabilizer.paired_admissible hm

theorem cycle_reading :
    v ∈ complexCone s O ↔ ∃! m, readsCycle hs b η v m := by
  rw [complexCone_fibre hs hb J.slice]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨m,hm⟩ := paired_exists hb J hc ha
    have t : readsCycle hs b η v m := ⟨a,hm,h⟩
    exact ⟨m,t,fun _ hy ↦ (cycle_marks_iff hs hb J hc hy t).mp rfl⟩
  rintro ⟨_,⟨a,ha,h⟩,_⟩
  exact ⟨a,Stabilizer.paired_admissible ha,h⟩

end BMSZ.Homogeneous
