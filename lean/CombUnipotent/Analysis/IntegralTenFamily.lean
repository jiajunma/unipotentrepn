import CombUnipotent.Analysis.IntegralTenTwoUpper
import CombUnipotent.Analysis.IntegralTenDoubling

/-! # The real forms and twists in the entire comparison of Section 10 -/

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
open Symplectic.Two ActualMargins
namespace ClassicalGroup

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

/-- An entry records the input twist, the first oscillator and the
cycle theory of its target. These determine the comparison relevant
to a given step of the induction. -/
structure Entry (A : ClassicalGroup) where
  S : ClassicalGroup
  C : Associated.{0} S.G
  l : ℕ
  B : Oscillator (S.G × A.G) l
  γ : UnitaryCharacter A.G

/-- Each intermediate group occurs at the prescribed signature.
The two block embeddings are common to all members. -/
structure Family (A U R : ClassicalGroup) (s : Kind) (xs : DualPart) (q : Signs) where
  source : (A.sig.p,A.sig.q) = q
  final : (U.sig.p,U.sig.q) = finalSig s xs q
  D : Associated.{0} U.G
  W : WeakAC.{0} U.G
  j : A.G →* R.G
  ι : U.G →* R.G
  cont : Continuous ι
  S : Cases s xs → ClassicalGroup
  kind : ∀ k, (S k).sig.kind = s
  signs : ∀ k, ((S k).sig.p,(S k).sig.q) = k.val.1
  C : ∀ k, Associated.{0} (S k).G
  l : Cases s xs → ℕ
  m : Cases s xs → ℕ
  n : Cases s xs → ℕ
  d : ∀ k, Diagram (S k) A U R (l k) (m k) (n k)
  phase : ∀ k, (d k).Phases
  left : ∀ k, (d k).j = j
  right : ∀ k, (d k).ι = ι
  χ : Cases s xs → UnitaryCharacter R.G
  γ : Cases s xs → UnitaryCharacter A.G
  twist : ∀ k g, (γ k).val g = (χ k).val (j g)
  simple : ∀ k, Positive.Irreducible (trivialFull (d k).ambient)
  forgets : ∀ k, Forgets D W ((χ k).val.comp ι)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}

namespace Family

variable (F : Family A U R s xs q)

def entry (k : Cases s xs) : Entry A :=
  ⟨F.S k,F.C k,F.l k,(F.d k).first,F.γ k⟩

abbrev space (k : Cases s xs) := Full (Symplectic.source (F.d k).ambient)

abbrev action (k : Cases s xs) : R.G → F.space k →L[ℂ] F.space k :=
  StarExact.weighted (F.χ k).val (trivialAction (F.d k).ambient)

private theorem signature_eq {a b : Signature} (hk : a.kind = b.kind)
    (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a
  cases b
  simp_all

theorem split (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (k : Cases s xs) :
    Split (F.S k).sig A.sig U.sig (kappa s xs.sum (q.1+q.2)) := by
  obtain ⟨hp,hr,_⟩ := test_data h.part h.star_even hv k.property
  have e := h.split hp hr
  have es : (F.S k).sig =
      ⟨s,k.val.1.1,k.val.1.2,valid_iff.mpr ⟨hr,by rw [hp]; exact h.parity⟩⟩ := by
    exact signature_eq (F.kind k) (congrArg Prod.fst (F.signs k)) (congrArg Prod.snd (F.signs k))
  have ea : A.sig = ⟨s.dual,q.1,q.2,h.src⟩ := by
    exact signature_eq ((F.d k).src.trans (congrArg Kind.dual (F.kind k)))
      (congrArg Prod.fst F.source) (congrArg Prod.snd F.source)
  have eu : U.sig = ⟨s.dual,(finalSig s xs q).1,(finalSig s xs q).2,h.last_valid hp hr⟩ := by
    exact signature_eq ((F.d k).tgt.trans (congrArg Kind.dual (F.kind k)))
      (congrArg Prod.fst F.final) (congrArg Prod.snd F.final)
  rw [es,ea,eu]
  exact e

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
