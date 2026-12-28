import CombUnipotent.Theory.GoodDoubleMomentAmount

/-! # Application to the oscillator models before any choice of a comparison -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Symplectic.Two
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
    (χ : UnitaryCharacter A.G)
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {μ θ φ : ℝ}
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

/-- Non-vacuity and control for every integral used by (10.4). -/
def Applies (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ θ φ : ℝ) : Prop :=
  Nonempty (d.Integrals χ π J μ) ∧
    ∀ Z : d.Integrals χ π J μ, All S.dg A.dg (exponent S A θ φ) Z.Ω.integrand

include hπ hb

theorem applies (h : Two.Margins S.sig A.sig U.sig μ)
    (w : Window S.sig A.sig U.sig μ θ φ) : Applies d χ π J μ θ φ := by
  have := S.σfinite
  have := A.σfinite
  refine ⟨?_,fun Z ↦ native Z h w⟩
  exact Two.construct h d.data.polar d.data.polar' d.data.spherical d.data.spherical'
    d.data.ht d.data.hr A.native.geometry (χ.strong π hπ)
    (ClassicalGroup.pairing hb) ((χ.bounded π J).mpr hb)
    (d.D.frames h.start) (d.D'.frames h.last) U.native.defining.data.identity

theorem split_model {κ : ℕ} (h : Split S.sig A.sig U.sig κ)
    (w : Budget κ μ θ φ) : Applies d χ π J μ θ φ :=
  applies d χ hπ hb (Margins.of_split h w.ordinary) (main_window h w)

theorem smaller_model {κ : ℕ} {s : Signature} (h : Split s A.sig U.sig κ)
    (hc : s.kind = .Cstar) (ht : S.sig.kind = .Cstar) (hn : S.sig.dim + 2 = s.dim)
    (w : Budget κ μ θ φ) : Applies d χ π J μ θ φ :=
  applies d χ hπ hb (Margins.smaller h w.ordinary hc ht hn).1
    (smaller_window h w hc ht hn)

end BMSZ.Theory.GoodDoubleMoment
