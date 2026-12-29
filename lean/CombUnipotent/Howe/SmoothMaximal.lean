import CombUnipotent.Howe.SmoothKernelQuotient

/-!
# The simple head and the positive quotient on the smooth tower

Uniqueness of the maximal kernel applies to the given topological
representative and every open quotient. Nonzero unitarizable quotients
are simple and their labels give the graph bijection.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

open UnitaryLift Analysis.SectionTen

theorem positive_simple {S : ClassicalGroup} {d : S.CoverData} {X Y : Action S.G}
    (a : CasselmanWallach d (operators X)) (k : InductionStep.Howe (operators X))
    (q : X.Quotient Y) (b : Unitarizable Y) (hy : Nontrivial Y.V) : Y.Simple := by
  obtain ⟨B,hc,hp,hi⟩ := b
  exact ⟨hy,(smooth_quotient (d := d) a q).positive_simple (howe_quotient k q)
    (reversed_unitary (X := Y) hc hp hi)⟩

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w) {a : Index}
  (ha : (tower P).Irr s.dual w a)

include h ha

theorem lift_kernel : InductionStep.Howe (operators (output P s z w a)) := by
  let X := (tower P).rep s.dual w a
  have c := (member P a ha.1).1
  have : PolynormableSpace ℂ X.V := c.poly
  have : Nontrivial X.V := ha.2.1
  let m : Action.Match X X := matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)
  obtain ⟨_,i,_,_,hi⟩ := lift_comparison P h ha.1 (P h) m
  let f : Action.Match ((P h).fullObject (operators X)) (output P s z w a) := matchOfEquiv i hi
  exact howe_quotient (X := (P h).fullObject (operators X)) ((P h).full_kernel c ha.2.2)
    (quotient_after (Action.quotient_self _) f)

theorem lift_head (hn : Nontrivial (output P s z w a).V) :
    ∃! M : Invariant (operators (output P s z w a)),
      MaximalIn (whole (operators (output P s z w a))) M :=
  (member P _ (closed P h ha.1)).1.simple_head (lift_kernel P h ha)

theorem lift_positive {Y : Action (groupAt s z).G}
    (q : (output P s z w a).Quotient Y) (b : Unitarizable Y) (hy : Nontrivial Y.V) :
    Y.Simple ∧ (tower P).Corresponds s z w a (tag s z (label Y)) := by
  have u := positive_simple (d := cover s z) (member P _ (closed P h ha.1)).1
    (lift_kernel P h ha) q b hy
  exact ⟨u,occurs_of_quotient P h ha u q⟩

theorem positive_label {Y : Action (groupAt s z).G}
    (q : (output P s z w a).Quotient Y) (b : Unitarizable Y) (hy : Nontrivial Y.V) :
    ∃ u : a ∈ sources P s z w, (graph P h ⟨a,u⟩).val = tag s z (label Y) := by
  have g := (lift_positive P h ha q b hy).2
  have u := mem_sources P g
  exact ⟨u,congrArg Subtype.val ((graph_iff P h ⟨a,u⟩ ⟨_,a,g⟩).mpr g)⟩

end BMSZ.Howe.SmoothTower
