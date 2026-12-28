import CombUnipotent.Theory.ParabolicCycles
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicCycles

/-! # Presenting weak cycles by the actual fibres of a good filtration -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {C : ClassicalSpace W} {s : Kind} {xs ys : DualPart}
  (O : OrbitRanks V ys) (hs : RowType C s 0)
  (h : ∀ j, j ∈ O.points ↔ j ∈ SignedAt s xs C.gradingSignature)
  (E : Type) [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] [IsNoetherian (Poly V) E]

/-- Index a fibre in the actual table by the graded orbit with its signed
diagram. The source table and the middle space can have different carriers. -/
def orbit (i : O.points) : atShape C xs :=
  (BMSZ.Moment.Signed.fixed hs xs).symm ⟨i.val,(h i.val).mp i.prop⟩

theorem orbit_label (i : O.points) :
    (BMSZ.Moment.Signed.fixed hs xs (orbit O hs h i)).val = i.val := by
  rw [orbit,Equiv.apply_symm_apply]

/-- Free presentation on the actual fibres of all normal layers.
No exact-sequence relations are needed for this rank calculation. -/
def layers : Fibres (atShape C xs) where
  ι := ↥O.points × ℕ
  base i := orbit O hs h i.1
  fibre i := Fibre (Layer E O.ideal i.2) (O.matrix i.1)
  add _ := inferInstance
  module _ := inferInstance
  finite i := by
    have : Module.Finite (Poly V) (power E O.ideal i.2) :=
      Module.Finite.of_fg (IsNoetherian.noetherian _)
    exact finite_fibre _ _
  sequence _ _ _ := False
  same := fun h ↦ False.elim h
  exact := fun h ↦ False.elim h

/-- The filtration is cut off at a power killing the graded module, only
on the bounded domain. Outside that domain the class will never be read. -/
def bounded : Prop :=
  Module.support (Poly V) E ⊆ PrimeSpectrum.zeroLocus (O.ideal : Set (Poly V))

def cutoff : ℕ :=
  if b : bounded O E then (Weak.nilpotent_of_support b).choose else 0

omit [Module ℂ E] [IsScalarTower ℂ (Poly V) E] in
theorem annihilated (b : bounded O E) : power E O.ideal (cutoff O E) = ⊥ := by
  rw [cutoff,dite_eq_left b]
  exact (Weak.nilpotent_of_support b).choose_spec

def classes : (layers O hs h E).K :=
  ∑ i : ↥O.points, ∑ k ∈ Finset.range (cutoff O E), (layers O hs h E).bundle (i,k)

theorem single (i : ↥O.points) (k : ℕ) :
    diagrams hs ((layers O hs h E).weak ((layers O hs h E).bundle (i,k))) =
      Finsupp.single i.val (finrank ℂ (Fibre (Layer E O.ideal k) (O.matrix i)) : ℤ) := by
  rw [(layers O hs h E).weak_bundle (i,k),diagrams,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  change Finsupp.single (BMSZ.Moment.Signed.fixed hs xs (orbit O hs h i)).val
    (finrank ℂ (Fibre (Layer E O.ideal k) (O.matrix i)) : ℤ) = _
  rw [orbit_label]

theorem coefficient (j) (hj : j ∈ O.points) (b : bounded O E) :
    diagrams hs ((layers O hs h E).weak (classes O hs h E)) j = Weak.multiplicity O E j := by
  rw [Weak.truncate O (annihilated O E b) hj,classes]
  simp only [map_sum,single,sum_apply]
  rw [Finset.sum_eq_single_of_mem (⟨j,hj⟩ : O.points) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hne : j ≠ i.val := fun e ↦ hi (Subtype.ext e.symm)
    simp [hne]

end WavefrontRow
end BMSZ.Theory
