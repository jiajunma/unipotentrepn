import CombUnipotent.Homogeneous.AdmissibleClasses

/-! # Nonnegative sums of actual admissible bundles in the integral and complex groups -/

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

open scoped TensorProduct

def orbitCone (s : Cover G C) (O : OrbitRanks V xs) :
    AddSubmonoid (familyBundles s O).K :=
  AddSubmonoid.closure (admissibleIntegral s O)

def complexCone (s : Cover G C) (O : OrbitRanks V xs) :
    AddSubmonoid (Classes (familyBundles s O)) :=
  AddSubmonoid.closure (admissiblePoints s O)

variable (hx : ∀ i : O.points, O.matrix i ∈ C.p)

include hb hx in
theorem orbitCone_map :
    (orbitCone s O).map (fibreOrder (classical_family O hs)) = Stabilizer.admissibleCone s O := by
  apply le_antisymm
  · rw [AddSubmonoid.map_le_iff_le_comap,orbitCone,AddSubmonoid.closure_le]
    intro x h
    obtain ⟨i,e,he⟩ := (admissible_classes hs hb hx x).mp h
    apply AddSubmonoid.mem_comap.mpr
    rw [he]
    exact Stabilizer.atom_mem e
  rw [Stabilizer.admissibleCone,AddSubmonoid.closure_le]
  rintro _ ⟨i,e,rfl⟩
  exact AddSubmonoid.mem_map.mpr ⟨_,AddSubmonoid.subset_closure (orbitLine_mem hs e),
    orbitLine_class hs e⟩

include hb hx in
theorem orbitCone_iff (x : (familyBundles s O).K) :
    x ∈ orbitCone s O ↔
      fibreOrder (classical_family O hs) x ∈ Stabilizer.admissibleCone s O := by
  rw [← orbitCone_map hs hb hx]
  exact (AddSubmonoid.mem_map_iff_mem (f := fibreOrder (classical_family O hs))
    (fibreOrder _).injective).symm

omit [FiniteDimensional ℂ V] in
theorem complexCone_iff (x : Classes (familyBundles s O)) :
    x ∈ complexCone s O ↔ ∃ y ∈ orbitCone s O, (1 : ℂ) ⊗ₜ[ℤ] y = x := by
  constructor
  · intro h
    unfold complexCone at h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      rw [admissiblePoints_eq] at hx
      obtain ⟨y,hy,he⟩ := hx
      exact ⟨y,AddSubmonoid.subset_closure hy,he⟩
    | zero => exact ⟨0,(orbitCone s O).zero_mem,TensorProduct.tmul_zero _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨c,hc,rfl⟩ := hy
      exact ⟨a+c,(orbitCone s O).add_mem ha hc,TensorProduct.tmul_add _ _ _⟩
  rintro ⟨y,hy,rfl⟩
  unfold orbitCone at hy
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy =>
    apply AddSubmonoid.subset_closure
    rw [admissiblePoints_eq]
    exact ⟨y,hy,rfl⟩
  | zero => rw [TensorProduct.tmul_zero]; exact (complexCone s O).zero_mem
  | add x y _ _ hx hy =>
    rw [TensorProduct.tmul_add]
    exact (complexCone s O).add_mem hx hy

end BMSZ.Homogeneous
