import CombUnipotent.Theory.ActualIntegrals

/-! # A single family comparison produces its filtration and the induction result -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

variable {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)
variable {t : Theta S X x} (a : A.toClassicalGroup.CoverData)
  (ea : A.cycles = lines a (SquareRoot.orbit p.tail))
  (b : S.toClassicalGroup.CoverData)
  (eb : S.cycles = lines b (SquareRoot.orbit p))

include ea in
theorem actual_uppers (ht : AmbientTests F) (hr : FixedReadings F)
    (r : Result X) (w : Witness X) :
    F.UpperBounds X.π w.pair A.order A.cycle := by
  obtain ⟨hc,hp⟩ := from_result s u a hd ea r
  exact FamilyBounds.family F a (p.program s u hd).setup (tests_of_ambient F ht)
    (fixed_readings F hr) hc hp w.pair A.order

include eb in
theorem actual_theory [hPrimitive : Fact (LocalData.PrimitiveOn D)] (reg : RegisteredRow D t)
    (c : t.Twists (p.program s u hd)) {w : Witness X}
    (m : t.Ambient (p.program s u hd) w) (hq : RowFrame.Quotients t) :
    Nonempty t.Theory := by
  have h (v : OrbitFrame S) : v.Reads := by
    apply v.reading b
    rwa [v.paint s] at eb
  refine reg.theory (GoodParameter.stageInput s) h ?_ hq
  intro r
  have ht := c.output m.full
  rw [eb] at ht
  obtain ⟨_,L,g,_⟩ := ht.2
  exact ⟨L,g⟩

include ea eb in
/-- The initial cycle computation supplies the filtration before
the induction argument asks for the theory of the selected lift. -/
theorem actual_row [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (hs : background S ∈ D.cycleStages)
    (ha : background A ∈ D.cycleStages) (reg : RegisteredRow D t)
    (c : t.Characters p) (he : t.Selected (p.program s u hd) F)
    (ht : AmbientTests F) (hr : FixedReadings F) (prev : Series p.tail X)
    {w : Witness X} (d : F.PrincipalData X.π w.pair A.cycle) :
    IntegralStep s u hd F t := by
  obtain ⟨_,hp,r⟩ := prev.verified.1.induction
  have hA := characterLaw_reset ha
  have hS := characterLaw_reset hs
  have c' := c.actions s u hd hA hS
  have hg := actual_uppers s u hd F a ea ht hr r w
  obtain ⟨ho,⟨m⟩⟩ := t.actual_ambient (p.program s u hd) F he
    (t.source_data _ w c' hp r) hg d
  have hq := Paper.Howe.actual_row s u hd F he ⟨a,_,ea⟩ prev
  obtain ⟨th⟩ := actual_theory s u hd b eb reg c' m hq
  have hrow : t.RowData s u :=
    ⟨c,fun h ↦ False.elim (by omega),fun _ ↦
      ⟨hA,hS,⟨th⟩,fun _ ↦ ⟨w,⟨m⟩⟩⟩⟩
  refine ⟨he,⟨w,readings_of_outputs s u hd F ht ho⟩,.next s u t hrow prev,
    (m.advance c' th hp r).1,fun v ↦ ⟨t.integral_exists v hp,fun I ↦ ?_⟩⟩
  exact (t.induction_step th hp r (m.change (prev.verified.1.unique r) c' I)).2

end BMSZ.Theory
