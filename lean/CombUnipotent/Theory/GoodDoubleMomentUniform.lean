import CombUnipotent.Theory.GoodAbsoluteExhaust

/-! # Uniform joint limits on both completed quotient realizations -/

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

variable {S A U : ClassicalGroup} {l m : ℕ} {B : Oscillator (S.G × A.G) l}
    {C : Oscillator (U.G × S.G) m} {μ θ φ : ℝ}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (Z : Two.Averages S.dg A.dg π J B C S.sig A.sig U.sig S.native.coord
      A.native.coord μ A.native.profile)

open Filter Bornology Topology

attribute [local instance] CompletedTensor.polynormable Symplectic.Two.model_poly

/-- The same cutoff is valid in both orders, including cutoffs extending
farther than a rectangular neighborhood in either variable. -/
def UniformLimit [PolynormableSpace ℂ E] [FirstCountableTopology E] : Prop :=
  ∀ {ι : Type} {f : Filter ι} {R T : ι → ℝ} {C : ι → Set (S.G × A.G)},
    Tendsto R f atTop → Tendsto T f atTop →
    (∀ᶠ i in f, MeasurableSet (C i) ∧ box S A (R i) (T i) ⊆ C i) →
    ∀ {X : Set (Triple E (Model l) (Model m))} {Y : Set (Triple V (Model l) (Model m))},
    IsVonNBounded ℂ X → IsVonNBounded ℂ Y →
    let F := fun i (z : Triple E (Model l) (Model m) × Triple V (Model l) (Model m)) ↦
      ∫ g in C i, Z.Ω.integrand g z.1 z.2 ∂S.dg.prod A.dg
    TendstoUniformlyOn F (fun z ↦ Z.I.left.form (Z.I.fromLeft z.1) (Z.I.fromLeftDual z.2))
      f (X ×ˢ Y) ∧
    TendstoUniformlyOn F (fun z ↦ Z.I.right.form (Z.I.fromRight z.1) (Z.I.fromRightDual z.2))
      f (X ×ˢ Y)

theorem OnRegion.uniform_limit [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (h : OnRegion Z) : UniformLimit Z := by
  have := S.σfinite
  have := A.σfinite
  intro ι f R T C hr ht hs X Y hx hy
  obtain ⟨w⟩ := (h (1/2) (1/2) ⟨by norm_num,by norm_num,by norm_num⟩).joint
  let a := S.sig.kind.alpha * (1/2)
  have ha : 0 < a := mul_pos S.sig.kind.alpha_pos (by norm_num)
  have hm : Tendsto (fun i ↦ min (a * R i) (a * T i)) f atTop := by
    refine tendsto_atTop.mpr fun r ↦ ?_
    filter_upwards [tendsto_atTop.mp (hr.const_mul_atTop ha) r,
      tendsto_atTop.mp (ht.const_mul_atTop ha) r] with i h₁ h₂
    exact le_min h₁ h₂
  have hu := w.estimate.exhaust (s := C) (continuous_exponent _ _ _ _).measurable
    zero_lt_one (hs.mono fun i hi ↦ ⟨hi.1,fun z hz ↦
      outside (by norm_num) (by norm_num) z fun hz' ↦ hz (hi.2 hz')⟩)
    hm Z.Ω.absolute hx hy
  obtain ⟨hl,hr,_⟩ := Z.agreement
  dsimp only
  simp only [← hl,← hr]
  exact ⟨hu,hu⟩

end BMSZ.Theory.GoodDoubleMoment
