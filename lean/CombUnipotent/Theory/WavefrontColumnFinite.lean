import CombUnipotent.Theory.WavefrontColumnImage

/-! # A finite separated kernel from admissibility and two finite translation spans -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

structure FiniteSeries (K E Y : Type) [TopologicalSpace K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] where
  J : Type
  [finite : Fintype J]
  b : J → K → ℂ
  cont : ∀ j, Continuous (b j)
  d : J → E →L[ℂ] ℂ
  v : J → Y

attribute [instance] FiniteSeries.finite

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {P K : Subgroup G} {dp : Measure P}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [T2Space E]
    {W : P →* (E →L[ℂ] E)} {f : G → ℂ}
    {ρ : Action G} (e : G → ρ.V →L[ℂ] E)
    (hr : ∀ h g y, e g (ρ.act h y) = e (g*h) y)
    (he : ∀ y z, (∀ g, e g y = e g z) → y = z)
    {T : K → E → ρ.V}
    (r : ∀ t x h, Frechet.Represents dp (vector W f t.val x h) (e h (T t x)))
variable [IsTopologicalGroup G] [BorelSpace G] [dp.IsHaarMeasure]
    [FirstCountableTopology E] [CompleteSpace E] [SeparatingDual ℂ E]
    (hp : IsClosed (P : Set G))
    (hw : ∀ x, Continuous (fun p ↦ W p x))
    (hf : Continuous f) (hs : HasCompactSupport f)

include he hr r hp hw hf hs in
theorem separated (ha : Admissible K ρ) (hb : Bifinite K f) :
    ∃ D : FiniteSeries K E ρ.V, ∀ t x, T t x = ∑ i, (D.b i t * D.d i x) • D.v i := by
  obtain ⟨A⟩ := hb.1.samples
  obtain ⟨B⟩ := hb.2.samples
  obtain ⟨Z,hZ,h⟩ := finite_range e hr he r ha A
  obtain ⟨J,j,v,d,ev⟩ := reconstruction e he r hp hw hf hs Z h
  let D : FiniteSeries K E ρ.V :=
    ⟨B.J × J,fun p ↦ B.b p.1,fun p ↦ B.cont p.1,fun p ↦ d (B.s p.1) p.2,fun p ↦ v p.2⟩
  refine ⟨D,fun t x ↦ ?_⟩
  rw [right_shift e he r B t x,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [ev,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
