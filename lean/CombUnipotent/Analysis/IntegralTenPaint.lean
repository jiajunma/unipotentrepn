import CombUnipotent.Analysis.IntegralTenOrdinaryProgram
import CombUnipotent.Analysis.IntegralTenStarPaint

/-! # One recursive parameter for the six families of (3.16) -/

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
open DualPart _root_.Quaternionic
variable {S A : Stage} {x : ℕ} {xs : DualPart}

inductive Paint (xs : DualPart)
  | plain (τ : PBP) (w : PPSet) (h : OrbitInput xs τ.γ) (ht : (τ,w) ∈ extended xs τ.γ)
  | symp (h : OrbitInput xs .C) (t : ExtC xs)
  | orth (h : OrbitInput xs .D) (t : ExtD xs)

namespace Paint

def tail : Paint (x :: xs) → Paint xs
  | .plain τ w h ht =>
    let a := descent_input h ht τ.isDescent_descended
    .plain τ.descended (w.descend τ.γ) a.1 a.2
  | .symp h t => .orth h.tail (Star.descendC' h t)
  | .orth h t => .symp h.tail (descendExtD h t)

def kind : Paint xs → Kind
  | .plain τ _ _ _ => ordinary τ.γ
  | .symp .. => .Cstar
  | .orth .. => .Dstar

def sign : Paint xs → Signs
  | .plain τ _ _ _ => τ.signature
  | .symp _ t => t.2.sign
  | .orth _ t => t.2.signature

def cycle : Paint xs → MarkedCycle
  | .plain τ w _ _ => (τ.cycle w).realize
  | .symp h t => markedC h t
  | .orth h t => markedD h t

structure Realizes (p : Paint xs) (S : Stage) : Prop where
  rows : S.rows = xs
  kind : S.sig.kind = p.kind
  sign : S.signs = p.sign
  cycle : S.cycle = p.cycle

theorem dual (p : Paint (x :: xs)) : p.tail.kind = p.kind.dual := by
  cases p with
  | plain τ w h ht =>
    exact (descent_labels (dp := xs) (Ordinary.descent_type τ.isDescent_descended)).1
  | symp | orth => rfl

theorem Realizes.successor {p : Paint (x :: xs)}
    (h : p.Realizes S) (a : p.tail.Realizes A) : Successor S A x :=
  ⟨by rw [h.rows,a.rows],by rw [h.kind,a.kind,p.dual]⟩

theorem plain_label {τ : PBP} {w : PPSet} {h : OrbitInput xs τ.γ}
    {ht : (τ,w) ∈ extended xs τ.γ} (b : (plain τ w h ht).Realizes S) :
    Ordinary.Label S τ w :=
  ⟨by rw [b.rows]; exact h,by rw [b.rows]; exact ht,b.kind,b.sign,b.cycle⟩

end Paint

end InductionStep

end BMSZ.Analysis.SectionTen
