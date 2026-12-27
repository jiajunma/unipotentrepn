import CombUnipotent.Theory.GoodSobolevHilbert

/-! # The underlying compact smooth vectors suffice for the compact Sobolev topology -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {A : Stage} {X : Smooth A} (b : Witness X)

/-- Every strong compact derivative of a single Hilbert vector,
recorded by words in finitely many compact generators. -/
def Vectors (b : Witness X) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℝ → A.native.K), (∀ i, Direction (d i)) ∧
    ∀ u : List (Fin n) → b.form.space.H,
      (∀ i w, HasDerivAt (fun t ↦ unitary b (d i) t (u w)) (u (i :: w)) 0) →
      ∃ x, Bar.inclusion b x = u []

theorem sobolev (he : Bar.Exponentials A)
    (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (hv : Vectors b) : Bar.Sobolev b := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.E := hc
  obtain ⟨n,d,hd,hu⟩ := hv
  choose D hD using fun i ↦ derivative (hd i) hc he
  have hs : Skew (Bar.inclusion b) D := fun i ↦ skew_generator (hd i) b (hD i)
  have hl : Lifts (Bar.inclusion b) D := fun u h ↦
    hu u (fun i w ↦ hilbert (hd i) b he (hD i) (h i w))
  apply seminorms (Bar.inclusion b) D hs (Bar.dense b) (Bar.injective b) hl
  exact fun i ↦ Word.derivative (p := d i) (hd i) (hD i)

/-- The set-theoretic part of the classical smooth globalization
theorem. In particular no continuity of the inverse is a premise. -/
def Globalization (S : Stage) : Prop :=
  ∀ X : Smooth S, GoodGrowth.Regular X → ∀ b : Witness X, Vectors b

theorem topology_of_globalization (he : Bar.Exponentials A) (h : Globalization A) :
    GoodGrowth.CompactTopology A :=
  fun X r b ↦ sobolev b he r.complete (h X r b)

end BMSZ.Theory.GoodSobolev
