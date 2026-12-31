import CombUnipotent.Theory.ScopedGood
import CombUnipotent.Theory.SplitReduction

/-! # The three branches of the full reduction, including the missing signature -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {L : A.Linear} {z : Signs} {U V R S : Type}

/-- A restriction model on the given type of full representations. -/
structure Sheet (D : LocalData) (U : Type) where
  model : IndexTwo
  member : model ∈ D.restrictions
  identify : U ≃ model.full

abbrev Sheet.sub (r : Sheet D U) := r.model.sub

def Sheet.system (r : Sheet D U) : Clifford U r.sub :=
  IndexTwo.reindex (hClifford.out _ r.member) r.identify

/-- Exactly the exceptional orthogonal case on pp. 88–89.
The diagram of size zero is excluded. -/
def TwoOrbits (xs : DualPart) (s : Kind) := s = .D ∧ xs ≠ [] ∧ good xs s = []

theorem twoOrbits_iff :
    TwoOrbits xs s ↔ twists xs s = 2 ∧ twists (good xs s) s = 1 := by
  cases s <;> simp [TwoOrbits,twists]

/-- In the positive very even orthogonal case only one of the two
connected packets is used in the count. -/
def Whole (D : LocalData) [hClifford : Fact (LocalData.CliffordOn D)] (U : Type)
    (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  if TwoOrbits xs s then
    ∃ (r : Sheet D U) (d : r.system.Oriented), Connected D {y // d.first y} xs s z .I
  else Full D U xs s z

theorem Full.empty (a : Full D U xs s z) (hn : ¬Fits xs s z) : IsEmpty U := by
  have hk := mt (relevant_I xs s z).mp hn
  unfold Full at a
  split at a
  · exact a.empty a.valid.1 hk
  · obtain ⟨P,hP,⟨e⟩,hc⟩ := a
    have hi := hc.empty hc.valid.1 hk
    exact ⟨fun x ↦ hi.false ((IndexTwo.reindex (hClifford.out _ hP) e).below x).choose⟩

namespace Whole
variable (a : Whole D U xs s z)
include a

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem valid : DualOrbit xs (root s) ∧ Form xs s z := by
  unfold Whole at a
  split at a
  · obtain ⟨_,_,hc⟩ := a
    exact hc.valid
  · exact a.valid

theorem empty (hn : ¬Fits xs s z) : IsEmpty U := by
  unfold Whole at a
  split at a
  · obtain ⟨r,d,hc⟩ := a
    have he := hc.empty hc.valid.1 (mt (relevant_I _ _ _).mp hn)
    exact ⟨fun x ↦ he.false (d.packetEquiv.symm x)⟩
  · exact a.empty hn

theorem missing (hn : ¬Fits xs s z) :
    IsEmpty U ∧ Construction.count? xs s z = some 0 := by
  refine ⟨a.empty hn,?_⟩
  rw [Construction.count?,ite_eq_left a.valid,Construction.count_spec a.valid.1,
    Induced,ite_eq_right hn]
  simp

end Whole

end BMSZ.Theory
