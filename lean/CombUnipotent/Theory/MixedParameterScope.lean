import CombUnipotent.Theory.MixedParameterPacket

/-! # Adding proved character laws leaves the actual lifts unchanged -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

/-- Enlarge the list of stages only by character laws already proved. -/
abbrev extendScope (D : LocalData) : LocalData := { D with
  cycleStages := {S | S ∈ D.cycleStages ∨ CharacterLaw S} }

variable {E : LocalData} {S A : Stage} {x : ℕ} {xs : DualPart}
  {X : Smooth A} {L : Stages}

theorem extended_character [a : Fact (LocalData.CharacterActionOn E)] :
    Fact (LocalData.CharacterActionOn (extendScope E)) :=
  ⟨fun S h ↦ h.elim (a.out S) id⟩

attribute [local instance] extended_character

theorem scalar : Nonempty (ScalarModel (extendScope E) S) ↔ Nonempty (ScalarModel E S) := by
  constructor <;> rintro ⟨t⟩ <;>
    exact ⟨⟨t.tests,t.registered,t.assigned,t.scalar,t.read⟩⟩

theorem same_row {p : Paint (x :: xs)} {s : p.Realizes S} {a : p.tail.Realizes A}
    {t : Theta S X x} : ModelRow (extendScope E) s a t ↔ ModelRow E s a t := by
  constructor
  · rintro ⟨c,d,r⟩
    refine ⟨c,fun h ↦ ?_,?_⟩
    · exact ⟨(d h).1,(d h).2.1,scalar.mp (d h).2.2⟩
    · intro h
      obtain ⟨⟨u,v,w⟩,m,e⟩ := r h
      exact ⟨⟨u,v,w⟩,m,e⟩
  · rintro ⟨c,d,r⟩
    refine ⟨c,fun h ↦ ?_,?_⟩
    · exact ⟨(d h).1,(d h).2.1,scalar.mpr (d h).2.2⟩
    · intro h
      obtain ⟨⟨u,v,w⟩,m,e⟩ := r h
      exact ⟨⟨u,v,w⟩,m,e⟩

theorem rows (a : RegisteredPlan E L) : RegisteredPlan (extendScope E) L where
  stages p := Or.inl (a.stages p)
  seed p := by
    obtain ⟨Y,h,hY⟩ := a.seed p
    exact ⟨Y,scalar.mpr h,hY⟩
  step p Y h := by
    obtain ⟨t,ht⟩ := a.step p Y h
    exact ⟨t,same_row.mpr ht⟩

private theorem choice_eq {U : Type*} {P Q : U → Prop}
    (h : ∀ t, P t ↔ Q t) (a : ∃ t, P t) (b : ∃ t, Q t) : a.choose = b.choose := by
  obtain rfl : P = Q := funext fun t ↦ propext (h t)
  rfl

/-- No quotient, orientation or tensor model in the original recursion
is reselected when the atlas is enlarged. -/
theorem same_plan [Fact (LocalData.CharacterActionOn E)] [Fact (LocalData.PrimitiveOn E)] (a : RegisteredPlan E L) :
    (rows a).plan = a.plan := by
  unfold RegisteredPlan.plan
  congr 1
  funext ys y p Y h
  apply Subtype.ext
  exact choice_eq (fun _ ↦ same_row) ((rows a).step p Y h) (a.step p Y h)

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool) (k : Key)

def construction [Fact (LocalData.CharacterActionOn E)] [Fact (LocalData.PrimitiveOn E)] (g : ConstructionModel E (b.charts r)) :
    ConstructionModel (extendScope E) (charts b r f) where
  stages := g.stages
  rows := rows g.rows
  tower := g.tower
  scope := by
    rintro _ (h|⟨i,rfl⟩)
    · exact Or.inl (g.scope h)
    · exact Or.inr (characters b i (f i))
  comparison := (same_plan g.rows).symm ▸ tower b r f g.comparison

end BMSZ.Theory.MixedParameter
