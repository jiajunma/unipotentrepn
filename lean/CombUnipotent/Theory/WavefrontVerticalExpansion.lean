import CombUnipotent.Theory.WavefrontVerticalAmplitude
import CombUnipotent.Theory.WavefrontVerticalCut

/-! # Local character expansions require only the common single-group regularity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {L G : Type} [Group L] [Group G] {p : CharacterSpace.Parabolic L G}
  {A : Tests C p.source} {B : Tests C p.target} {hp : Isotropic C P}
  {ν : Measure (Vertical C P)} {S : Set L} {s : Kind} {ys : DualPart}

def Context.SourceExpansion (D : Context hp s ys p) (π : Action L)
    (m : OrbitCycle hp.adapted.space ys) : Prop :=
  Asymptotic D.A π D.a D.fourier.dY (middlePoint hp) D.source m

theorem Context.source_of_cut [TopologicalSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]
    [T2Space L] (D : Context hp s ys p) (hW : Window p D.A D.B S)
    {μ : Measure L} {π : Action L} (hr : Column.Regular μ p.source π)
    (hS : IsCompact S) {m : OrbitCycle hp.adapted.space ys} (h : D.SourceExpansion π m) :
    Source (D.cut hW) π m :=
  ⟨regular_on_compact hr hS (D.cut_support hW),h⟩

/-- The two independent expansions for a fixed parabolic. Their context
has no character identity and need not carry a global integrable density. -/
def ScopedCharacter.Expansions (R : ScopedCharacter) : Prop :=
  ∃ D : Context R.J.hp R.J.s R.J.xs R.p, ∀ e,
    R.J.restriction e ∈ R.J.source.bounded →
      D.SourceExpansion (R.π e) (R.J.source.wf (R.J.restriction e)) ∧
      Target D (R.ρ e) (R.J.target.wf (R.J.normalized e))

theorem ScopedCharacter.ordinary_of_expansions (R : ScopedCharacter)
    [TopologicalSpace R.L] [MeasurableSpace R.L] [OpensMeasurableSpace R.L] [T2Space R.L]
    {μ : Measure R.L} (hr : ∀ e, Column.Regular μ R.p.source (R.π e))
    (hw : ∀ D : Context R.J.hp R.J.s R.J.xs R.p,
      ∃ S : Set R.L, IsCompact S ∧ Window R.p D.A D.B S)
    (h : R.Expansions) : R.Ordinary := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨S,hS,he⟩ := hw D
  refine ⟨D.cut he,fun e h ↦ ?_⟩
  exact ⟨D.source_of_cut he (hr e) hS (hd e h).1,(hd e h).2⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
