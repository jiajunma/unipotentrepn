import CombUnipotent.Theory.ActualIntegralFinal

/-! # Cycle identities on the selected matrix integral -/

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
open Analysis (CompletedTensor Model)
open FinalTwist Orbit.MYD _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {y : T.A} {v : MarkedCycle}
variable {S A : Stage} {X : Smooth A} {x : ℕ} {t t' : Theta S X x} {e : Fin 2}
  {b c : Witness X} {I : t.Integral b} {J : t'.Integral c} {u : MarkedCycle}

namespace IntegralLabel

section
variable (t : Theta S X x) (w : Witness X)

theorem same_matrix {a : ClassicalGroup.Entry A.toClassicalGroup} (he : a = t.entry)
    {P : Seminorm ℂ (CompletedTensor X.E (Model a.l))}
    {Q : Seminorm ℂ (CompletedTensor w.U (Model a.l))} {c : ℝ}
    (I : Analysis.MatrixIntegral A.dg (Analysis.Symplectic.coefficients
      (a.γ.twist X.π) w.pair) (fun g ↦ a.B.coeff (1,g)) P Q c) :
    ∃ J : t.Integral w, HEq J.matrix I ∧
      HEq ((Analysis.Symplectic.target t.Ω).onQuotient J.matrix)
        ((Analysis.Symplectic.target a.B).onQuotient I) := by
  subst a
  exact ⟨⟨P,Q,c,I⟩,HEq.rfl,HEq.rfl⟩

variable (P : Program S A) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind P.orbit A.signs)

/-- Equality after transporting along the selected entry of the family.
The same integral furnishes the second lift's input and the first
quotient in the row recursion, prior to the output twist. -/
theorem selected_matrix (he : t.Selected P F)
    (Z : (F.d (picked P)).Integrals (F.γ (picked P)) X.π w.pair A.order) :
    ∃ J : t.Integral w, HEq J.matrix (Z.I.source.step 1) ∧
      HEq ((Analysis.Symplectic.target t.Ω).onQuotient J.matrix)
        (FamilyBounds.intermediate (F.d (picked P)) Z) :=
  same_matrix t w (a := F.entry (picked P)) he (Z.I.source.step 1)

end

variable {x : ℕ} (p : Paint (x :: xs)) (e : Fin 2)
  (M : LiftPlan) (hd : 2 ≤ (M.obj p).sig.dim) {U R : ClassicalGroup}
  (F : (M.obj p.tail).Family U R (M.obj p).sig.kind
    (p.program (M.labels p) (M.labels p.tail) hd).orbit (M.obj p.tail).signs)
  (a : (M.obj p).toClassicalGroup.CoverData)
  (t : Theta (M.obj p) (M.rep p.tail) x)

/-- The first test selected for the induction is literally the source
of the second lift. Both descriptions use the same matrix integral. -/
def Linked (v : MarkedCycle) (w : Witness (M.rep p.tail)) : Prop :=
  let P := p.program (M.labels p) (M.labels p.tail) hd
  let i := picked P
  ∀ Z : (F.d i).Integrals (F.γ i) (M.rep p.tail).π w.pair (M.obj p.tail).order,
    ∃ J : t.Integral w, HEq J.matrix (Z.I.source.step 1) ∧
      HEq ((Analysis.Symplectic.target t.Ω).onQuotient J.matrix)
        (FamilyBounds.intermediate (F.d i) Z) ∧
      FamilyBounds.Realized a (SquareRoot.orbit p)
        (signed (M.obj p) e (t.quotient w J)) v

/-- Read the class of the marked representative from the two-stage
integrals. The first lift carries the output character of (3.16)
before the optional final determinant of the packet label. -/
def Compared (v : MarkedCycle) : Prop :=
  let P := p.program (M.labels p) (M.labels p.tail) hd
  ACResult.linearPre e (outputMap P.after (predicted P)) = v ∧
    (∀ w : Witness (M.rep p.tail), ∀ I : (M.next p).Integral w,
      FamilyBounds.Realized a (SquareRoot.orbit p)
        (signed (M.obj p) e ((M.next p).quotient w I)) v) ∧
    (∀ w : Witness (M.rep p.tail), ∀ J : t.Integral w,
      FamilyBounds.Realized a (SquareRoot.orbit p)
        (signed (M.obj p) e (t.quotient w J)) v) ∧
    ∃ w : Witness (M.rep p.tail),
      IntegralReadings (M.labels p) (M.labels p.tail) hd F (M.rep p.tail) w ∧
      (∀ k, ∀ Z : (F.d k).Integrals (F.γ k) (M.rep p.tail).π w.pair (M.obj p.tail).order,
        FamilyBounds.Classes F k Z (M.obj p.tail).cycle) ∧
      Linked p e M hd F a t v w

theorem compare (h : GoodIntegral.Matched M C s z y v p e)
    (d : CharacterLaw (M.obj p))
    (ha : (M.obj p).cycles = lines a (SquareRoot.orbit p))
    (hr : FixedReadings F)
    (ht : IntegralStep (M.labels p) (M.labels p.tail) hd F t)
    {i : Model (M.next p).l ≃L[ℂ] Model t.l}
    (hi : ∀ w u, ∀ (I : (M.next p).Integral w) (J : t.Integral u),
      IntegralChange.IntegralMatches i I J) :
    Compared p e M hd F a t (C.ac (x :: xs) s z y) := by
  let P := p.program (M.labels p) (M.labels p.tail) hd
  have other (w : Witness (M.rep p.tail)) (J : t.Integral w) :
      FamilyBounds.Realized a (SquareRoot.orbit p)
        (signed (M.obj p) e (t.quotient w J)) (C.ac (x :: xs) s z y) := by
    obtain ⟨I⟩ := (M.integral p w).1
    exact chart_quotient h d a ha (hi w w I J)
  obtain ⟨w,hw⟩ := ht.read
  refine ⟨?_,quotient h d a ha,other,w,hw,
    (fun k Z ↦ FamilyBounds.classes F k Z P.setup hr hw.outputs),?_⟩
  · exact (congrArg (ACResult.linearPre e) (P.formula_eq.trans (M.labels p).cycle)).trans
      ((prediction h).trans (has h d).1.symm)
  intro Z
  obtain ⟨J,hJ,hu⟩ := selected_matrix t w P F ht.selected Z
  exact ⟨J,hJ,hu,other w J⟩

end IntegralLabel

end BMSZ.Theory
