import CombUnipotent.Analysis.IntegralTenCharacters

/-! # The induction with an empty diagram as its only base -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}

/-- Recursion on the number of nonempty dual rows of the actual parameter.
The initial constructor is available precisely at the empty list. -/
inductive Series : {xs : DualPart} → Paint xs → {S : Stage} → Smooth S → Prop where
  | empty {p : Paint []} {A : Stage} {X : Smooth A}
      (a : p.Realizes A) (D : Origin A) (L : Line X) (hc : L.Correct) : Series p X
  | next {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {S A : Stage} {X : Smooth A}
      (s : p.Realizes S) (a : p.tail.Realizes A)
      (T : Theta S X x) (d : T.RowData s a) (previous : Series p.tail X) : Series p T.rep

namespace Series

variable {xs : DualPart} {p : Paint xs} {Y : Smooth S}

theorem verified (h : Series p Y) :
    Built p Y ∧ (S.sig.dim ≤ 1 → ∃ L : Line Y, L.Correct) := by
  induction h with
  | empty a D L c => exact ⟨Built.seed a D L c,fun _ ↦ ⟨L,c⟩⟩
  | @next xs x p S A X s a T d _ ih =>
    by_cases h : S.sig.dim ≤ 1
    · obtain ⟨ha,hs,⟨D⟩⟩ := d.small h
      have h₀ := (T.descent.small h).2.2.2.2
      obtain ⟨L,_⟩ := ih.2 (by omega)
      obtain ⟨L',hc⟩ := T.singleton h ha hs L
      exact ⟨.start s (D.initial s h L' hc),fun _ ↦ ⟨L',hc⟩⟩
    · have hn : 2 ≤ S.sig.dim := by omega
      obtain ⟨ha,hs,⟨D⟩,k⟩ := d.large hn
      exact ⟨.step s a hn T D (d.characters.actions s a hn ha hs) k ih.1,
        fun hl ↦ (h hl).elim⟩

theorem theorem_10_9 (h : Series p Y) :
    Result Y ∧ S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 :=
  h.verified.1.theorem_10_9

theorem theorem_5_1 (h : Series p Y) :
    Nontrivial Y.E ∧ Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) ∧
    (∃ B : Form Y.E, UnitaryForm (fun g ↦ Y.π g) B) ∧
    Genuine S.native.defining Y.π ∧ annihilator Y.d = S.ideal ∧
    S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 :=
  h.verified.1.theorem_5_1

theorem identifies {p : Paint (x :: xs)} {s : p.Realizes S} {a : p.tail.Realizes A}
    (hn : 2 ≤ S.sig.dim) (T : Theta S X x) (d : T.RowData s a)
    (previous : Series p.tail X) (b : Witness X) (I : T.Integral b) : T.Identifies I := by
  obtain ⟨ha,hs,⟨D⟩,k⟩ := d.large hn
  exact Built.identifies s a hn T D (d.characters.actions s a hn ha hs) k previous.verified.1 b I

end Series

end InductionStep

end BMSZ.Analysis.SectionTen
