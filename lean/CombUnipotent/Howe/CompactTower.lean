import CombUnipotent.Howe.CompactOrder

/-!
# Lifts out of a compact member on the smooth tower

Every such label has an invariant inner product and the estimate
with the full exponent. A simple source maps to its unique partner
whenever the lift is nonzero.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  [CompactSpace (groupAt s.dual w).G] {x : Index} (a : x ∈ (tower P).cw s.dual w)
include h a

theorem compact_output :
    Unitarizable (output P s z w x) ∧
    HasOrder (cover s z) (output P s z w x)
      (((groupAt s.dual w).sig.dim : ℝ) - (groupAt s z).sig.kind.nu (groupAt s z).sig.dim) := by
  let X := (tower P).rep s.dual w x
  have c := (member P _ a).1
  have : PolynormableSpace ℂ X.V := c.poly
  let m : Action.Match X X := matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)
  obtain ⟨_,i,_,_,hi⟩ := lift_comparison P h a (P h) m
  let f : Action.Match ((P h).fullObject (operators X)) (output P s z w x) := matchOfEquiv i hi
  exact ⟨(unitary_match f).mp ((P h).compact_unitary c),
    (order_match f).mp (compact_full_order (P h) c)⟩

omit a in
theorem compact_partner (b : (tower P).Irr s.dual w x) (hn : Nontrivial (output P s z w x).V) :
    (output P s z w x).Simple ∧
      (tower P).Corresponds s z w x ((tower P).lift s z w x) := by
  obtain ⟨t,ht⟩ := lift_positive P h b (Action.quotient_self _) (compact_output P h b.1).1 hn
  exact ⟨t,(member P _ (closed P h b.1)).2 ▸ ht⟩

end BMSZ.Howe.SmoothTower
