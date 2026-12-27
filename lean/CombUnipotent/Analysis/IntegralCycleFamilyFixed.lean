import CombUnipotent.Analysis.IntegralCycleFamilySubquotient

/-! # The real forms from the preceding result -/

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

open SquareRoot

section
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)

/-- Fix the middle theory on stabilizer lines and the last one on the
whole bounded domain. No rank constraint is imposed on the sum. -/
structure FixedReadings : Prop where
  middle : ∀ k, F.C k = lines (F.phase k).middle xs
  target : ∀ k, F.D = assignment (F.phase k).target (doubledOrbit s xs (q.1+q.2))

theorem fixed_readings (h : FixedReadings F) : Readings F := by
  intro k
  rw [h.middle k,h.target k]
  exact ⟨line_reading _ _,interpreted _ _⟩
end

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (d : A.toClassicalGroup.CoverData)
  (T : InductionStep.Theta S X x) (hd : 2 ≤ S.sig.dim)

def FixedRows (P : Program S A) : Prop :=
  (∃ b : Witness X, T.Source P b) →
    ∃ (b : Witness X) (U R : ClassicalGroup)
      (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs),
      T.Source P b ∧ T.Selected P F ∧ AmbientTests F ∧ FixedReadings F ∧
        F.PrincipalData X.π b.pair A.cycle

theorem principal_rows {P : Program S A} (h : FixedRows T P) : PrincipalRows T P := by
  intro hv
  obtain ⟨b,U,R,F,hb,he,ht,hr,hp⟩ := h hv
  exact ⟨b,U,R,F,hb,he,tests_of_ambient F ht,fixed_readings F hr,hp⟩

/-- The source needs only the previous result. The domain of the cycle
theory has been fixed independently of the input representation. -/
theorem from_result (e : A.cycles = lines d (orbit p.tail)) (r : Result X) :
    Layers.Admits A.dk A.native.K.subtype X.π ∧
      onOrbit d (DualPart.momentDescent (p.program s u hd).orbit (A.signs.1+A.signs.2))
        X.π A.cycle := by
  have ha := r.cycle
  rw [e] at ha
  have he := orbit_source s u hd
  rw [A.dimension_eq] at he
  refine ⟨ha.1.2.1,?_⟩
  change onOrbit d (DualPart.momentDescent (p.program s u hd).orbit A.sig.dim) X.π A.cycle
  rw [he]
  exact ha.2

theorem real_forms (e : A.cycles = lines d (orbit p.tail)) (r : Result X)
    (h : PrincipalRows T (p.program s u hd)) : T.RealForms (p.program s u hd) := by
  intro hv
  obtain ⟨b,U,R,F,hb,he,ht,hr,hp⟩ := h hv
  obtain ⟨hu,hw⟩ := from_result s u d hd e r
  exact ⟨b,U,R,F,hb,he,family F d (p.program s u hd).setup ht hr hu hw b.pair A.order,hp⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
