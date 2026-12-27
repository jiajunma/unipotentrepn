import CombUnipotent.Analysis.IntegralTenSingleton

/-! # Marks at the origin for every small initial character -/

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

def originCycle (s : Kind) (p : Signs) : MarkedCycle :=
  if s = .B then
    if p.1 = 0 then MYD.generator [(0,-1)] else MYD.generator [(1,0)]
  else MYD.generator []

theorem marks_zero {E : ILS} (hz : (sig E.unmark).1 + (sig E.unmark).2 = 0) :
    E.marked = ILS.marked [] := by
  induction E with
  | nil => rfl
  | cons z E ih =>
    simp only [ILS.unmark,List.map_cons,SYD.sig] at hz
    have h : (sig (ILS.unmark E)).1 + (sig (ILS.unmark E)).2 = 0 := by
      simp only [ILS.unmark]
      omega
    have hx : z.1 = 0 := by omega
    have hy : z.2 = 0 := by omega
    apply ILS.marked_eq.mpr
    intro i
    cases i with
    | zero => exact Prod.ext hx hy
    | succ i => simpa [markedRows] using ILS.marked_eq.mp (ih h) i

theorem Ordinary.Label.small {τ : PBP} {w : PPSet} (h : Ordinary.Label S τ w)
    (hn : S.sig.dim ≤ 1) : S.cycle = originCycle S.sig.kind S.signs := by
  have he : τ.depth = 0 := by
    apply (depth_iff h.input h.member).mpr
    rw [← h.dim]
    have ha := ((valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid).2
    change S.sig.dim % 2 = _ at ha
    rw [h.kind] at ha
    have he : S.sig.dim % 2 = S.sig.dim := Nat.mod_eq_of_lt (by omega)
    rw [← he,ha]
    cases τ.γ <;> rfl
  have hs := PBP.empty_signature he
  rw [h.kind,h.cycle,h.signature,τ.cycle_empty w he]
  cases e : τ.γ <;> rw [e] at hs <;>
    simp [PBP.tag,ordinary,AC.base,ACResult.realize,originCycle,MYD.generator] at hs ⊢ <;>
    simp [hs]

theorem Star.Label.small {γ : RootType} {E : ILS} (h : Star.Label S γ E)
    (hn : S.sig.dim ≤ 1) : S.cycle = originCycle S.sig.kind S.signs := by
  have hs := ((valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid).2
  change S.sig.dim % 2 = _ at hs
  have hk : S.sig.kind ≠ .B := by
    rcases h.kind with ⟨_,he⟩|⟨_,he⟩ <;> simp [he]
  rw [ite_eq_right hk] at hs
  have hz : (sig E.unmark).1 + (sig E.unmark).2 = 0 := by
    rw [← h.sign]
    change S.sig.dim = 0
    omega
  rw [h.cycle,originCycle,ite_eq_right hk,MYD.generator,marks_zero hz]
  rfl

theorem Paint.Realizes.small {p : Paint xs} (h : p.Realizes S) (hn : S.sig.dim ≤ 1) :
    S.cycle = originCycle S.sig.kind S.signs := by
  cases p with
  | plain => exact (Paint.plain_label h).small hn
  | symp hi t => exact (Star.labelC hi t h.rows h.kind h.sign h.cycle).small hn
  | orth hi t => exact (Star.labelD hi t h.rows h.kind h.sign h.cycle).small hn

end InductionStep

end BMSZ.Analysis.SectionTen
