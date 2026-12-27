import CombUnipotent.Analysis.IntegralCycleFamilyTwist

/-! # Both geometric estimates for every signature and input character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)

/-- The actual input twists are specified on the compact subgroup.
This is weaker than specifying the ambient twist on all of its group. -/
def Tests : Prop :=
  ∀ (k : Cases s xs) (g : A.native.K), (F.γ k).val g = choice A k.val.2 g

def AmbientTests : Prop :=
  ∀ (k : Cases s xs) (g : R.native.K), (F.χ k).val g = choice R k.val.2 g

theorem tests_of_ambient (h : AmbientTests F) : Tests F := by
  intro k g
  have e := from_compact k.val.2 (F.χ k).val (h k)
  rw [F.twist,e,← F.left k]
  exact restrict_left (F.d k) _ _

theorem output_test (h : AmbientTests F) (k : Cases s xs) (g : U.G) :
    (F.χ k).val (F.ι g) = choice U k.val.2 g := by
  rw [from_compact k.val.2 (F.χ k).val (h k),← F.right k]
  exact restrict_right (F.d k) _ _

/-- Compatibility with the actual filtration readings at the middle and
last groups. No equality or upper bound on either lift occurs here. -/
def Readings : Prop :=
  ∀ k, interpretation (F.phase k).middle xs (F.C k) ∧
    interpretation (F.phase k).target (doubledOrbit s xs (q.1+q.2)) F.D

theorem readings_of_assignment
    (h : ∀ k, F.C k = assignment (F.phase k).middle xs)
    (e : ∀ k, F.D = assignment (F.phase k).target (doubledOrbit s xs (q.1+q.2))) :
    Readings F := by
  intro k
  rw [h k,e k]
  exact ⟨interpreted _ _,interpreted _ _⟩

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {w : MarkedCycle}

/-- The two geometric upper bounds in every real form. The source class
is needed only once, before any twist or choice of first integral. -/
theorem family (a : A.CoverData) (h : Setup s xs q)
    (ht : Tests F) (hc : Readings F)
    (hu : Layers.Admits A.dk A.native.K.subtype π)
    (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) π w)
    (J : Pairing X Y) (μ : ℝ) : F.UpperBounds π J μ w := by
  intro k
  have ho (hb : k.val.2 = true) : A.sig.kind = .B ∨ A.sig.kind = .D := by
    rw [(F.d k).src,F.kind k]
    rcases switched k hb with hs|hs <;> simp [hs,Kind.dual]
  have hp := twist a (F.γ k) ho (from_compact _ _ (ht k)) hw
  have he := (test_data (q := q) h.part h.star_even (Submodule.zero_mem _) k.prop).1
  exact diagram (F.d k) (F.phase k) h (F.kind k) F.source (F.signs k) he F.final (hc k).1
    (hc k).2 (twist_admits hu continuous_subtypeVal (F.γ k)) hp J μ

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
