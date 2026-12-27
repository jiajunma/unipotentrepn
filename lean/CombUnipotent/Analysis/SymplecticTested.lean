import CombUnipotent.Analysis.IntegralTenTest
import CombUnipotent.Analysis.SymplecticGrowthLift

/-! # The concrete corrected member supplies both cycle comparisons -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

open StarExact StarExact.IntegralTests SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult

section
attribute [local instance] Two.model_poly CompletedTensor.polynormable
variable {l : ℕ} {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {π : H →* (E →L[ℂ] E)} {J : Pairing E V}
  (A : Oscillator (G × H) l)

variable [MeasurableSpace H] {dh : Measure H}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {b : ℝ} {Φ : H → Pairing E V}
  (I : MatrixIntegral dh Φ (fun h ↦ A.coeff (1,h)) p q b)

variable [PolynormableSpace ℂ E] [FirstCountableTopology G]

theorem integral_strong (x : CompletedTensor E (Model l) ⧸ I.form.ker) :
    Continuous fun g ↦ (target A).onQuotient I g x := by
  obtain ⟨z,rfl⟩ := I.form.ker.mkQ_surjective x
  have hc (y : Model l) : Continuous fun g ↦ (target A).act g y :=
    (A.strong y).comp (continuous_id.prodMk continuous_const)
  exact I.form.ker.continuous_mkQ.comp
    (OpenCell.Closure.right_continuous (S := fun g ↦ (target A).act g) hc z)

end

theorem weighted_strong {D : Type*} [TopologicalSpace D] [Group D]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
    (u : D →* ℂ) (hu : Continuous u)
    (v : D → X →L[ℂ] X) (hv : ∀ x, Continuous fun g ↦ v g x) (x) :
    Continuous fun g ↦ StarExact.weighted u v g x :=
  hu.smul (hv x)

universe w
namespace Two
open ActualMargins Heisenberg.TensorIdentification
attribute [local instance] model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

theorem Normalization.tested_growth
    {l m n : ℕ} {G H L Y : Type*}
    [Group G] [Group H] [Group L] [Group Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
    {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
    {u : Y → Coord U.rank} {s : L → Coord R.rank}
    {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
    [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
    {E : Type w} {V : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
    {π : G →* (E →L[ℂ] E)} {J : Pairing E V}
    [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
    {j : G →* L} {ι : Y →* L}
    {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
    (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)
    {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
    (N : Normalization F j ι)
    [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [BorelSpace G] [BorelSpace H] [BorelSpace L]
    [SecondCountableTopology G] [SecondCountableTopology L]
    [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
    [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]
    [ContinuousSMul ℂ E] [IsTopologicalAddGroup V] {κ : ℕ}
    {Kc : Type*} [Group Kc] [TopologicalSpace Kc] [CompactSpace Kc] [ContinuousInv Kc]
    [MeasurableSpace Kc] [OpensMeasurableSpace Kc] [SecondCountableTopology Kc]
    {dk : Measure Kc} [IsFiniteMeasure dk] {i : Kc →* L}
    [FirstCountableTopology Y] {a b : Three} {P Q : MarkedCycle} {A : WeakAC.{w} Y}
    (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : L →* ℂ) (hχ : Continuous χ)
    (γ' : UnitaryCharacter G) (he : ∀ g, γ'.val g = χ (j g))
    (hn : dh ≠ 0) (hi : Positive.Irreducible (trivialFull O))
    (hc : Continuous i) (hι : Continuous ι)
    (geo : ∀ Z : Averages dh dg (γ'.twist π) J B C S T U t r μ Ξ',
      Convergent d' T.kind.mult (T.kind.nu T.dim) S.dim Ξ' (γ'.twist π) J →
      Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
        ((Symplectic.target B).onQuotient (Z.I.source.step 1))
        (Pairing.reduce (Z.I.source.form 1)) →
      Geometry B (Z.I.source.step 1) (γ'.twist π) a P ∧
      Geometry C Z.I.left ((Symplectic.target B).onQuotient (Z.I.source.step 1)) b Q ∧
      A.has (weighted (χ.comp ι) ((Symplectic.target C).onQuotient Z.I.left))
        (forget b.integral)) :
    ∃ T' : SectionTen.Tested dg dk i j ι A (coefficients π J) (weighted χ (trivialAction O)) a b P Q,
      (∀ y, ‖χ (ι y)‖ = 1) → Moderate (RadialGrowth.weight u) T'.out := by
  obtain ⟨X,hX,Z,D,H,I,_⟩ :=
    N.summand d d' d₀ (κ := κ) (k := S.dim) (.inl ⟨h,rfl⟩) hμ hπ hJ hf γ' hn hi
  obtain ⟨P',hP,hm⟩ := Z.full_integral X hX d D H.comparison I
  obtain ⟨ha,hb,hz⟩ := geo Z (by rw [(Margins.of_split h hμ).mult]; exact H.tests.1) H.tests.2.1
  have hr := compact_of_ambient (dk := dk) (Z.I.ambient D hX.first (laws X O j)) hc hP χ hχ
  have hζ : Continuous (χ.comp ι) := hχ.comp hι
  have ht' := weighted_strong (χ.comp ι) hζ ((target C).onQuotient Z.I.left)
    (integral_strong C Z.I.left)
  have hm' := hm.weighted χ γ' he
  have hu : a.bounded P ∧ b.bounded Q := ⟨ha.bounded _ _ H.first,hb.bounded _ _ H.last⟩
  let hp := Tested.of_quotient (j := j) (ι := ι) (i := i) (a := a) (b := b) (A := A)
    Z.I.left.form.ker hr ht' hm' hu hz
  refine ⟨hp,fun hc' ↦ ?_⟩
  have r₀ := RadialGrowth.on_integral Z.I.left F.last (Margins.of_split h hμ).last
  exact RadialGrowth.twist r₀ (χ.comp ι) hc'

theorem Normalization.tested
    {l m n : ℕ} {G H L Y : Type*}
    [Group G] [Group H] [Group L] [Group Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
    {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
    {u : Y → Coord U.rank} {s : L → Coord R.rank}
    {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
    [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
    {E : Type w} {V : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
    {π : G →* (E →L[ℂ] E)} {J : Pairing E V}
    [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
    {j : G →* L} {ι : Y →* L}
    {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
    (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)
    {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
    (N : Normalization F j ι)
    [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [BorelSpace G] [BorelSpace H] [BorelSpace L]
    [SecondCountableTopology G] [SecondCountableTopology L]
    [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
    [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]
    [ContinuousSMul ℂ E] [IsTopologicalAddGroup V] {κ : ℕ}
    {Kc : Type*} [Group Kc] [TopologicalSpace Kc] [CompactSpace Kc] [ContinuousInv Kc]
    [MeasurableSpace Kc] [OpensMeasurableSpace Kc] [SecondCountableTopology Kc]
    {dk : Measure Kc} [IsFiniteMeasure dk] {i : Kc →* L}
    [FirstCountableTopology Y] {a b : Three} {P Q : MarkedCycle} {A : WeakAC.{w} Y}
    (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : L →* ℂ) (hχ : Continuous χ)
    (γ' : UnitaryCharacter G) (he : ∀ g, γ'.val g = χ (j g))
    (hn : dh ≠ 0) (hi : Positive.Irreducible (trivialFull O))
    (hc : Continuous i) (hι : Continuous ι)
    (geo : ∀ Z : Averages dh dg (γ'.twist π) J B C S T U t r μ Ξ',
      Convergent d' T.kind.mult (T.kind.nu T.dim) S.dim Ξ' (γ'.twist π) J →
      Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
        ((Symplectic.target B).onQuotient (Z.I.source.step 1))
        (Pairing.reduce (Z.I.source.form 1)) →
      Geometry B (Z.I.source.step 1) (γ'.twist π) a P ∧
      Geometry C Z.I.left ((Symplectic.target B).onQuotient (Z.I.source.step 1)) b Q ∧
      A.has (weighted (χ.comp ι) ((Symplectic.target C).onQuotient Z.I.left))
        (forget b.integral)) :
    Nonempty (SectionTen.Tested dg dk i j ι A (coefficients π J) (weighted χ (trivialAction O)) a b P Q) := by
  obtain ⟨T',_⟩ := N.tested_growth (dk := dk) d d' d₀ h hμ hπ hJ hf χ hχ γ' he hn hi hc hι geo
  exact ⟨T'⟩


end Two
end BMSZ.Analysis.Symplectic
