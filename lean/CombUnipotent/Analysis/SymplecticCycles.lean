import CombUnipotent.Analysis.SymplecticNormalization
import CombUnipotent.Analysis.IntegralEquality

/-! # From the Haar projections to both cycle comparisons in Section 10.2 -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology


open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open SectionTen
open scoped Classical

section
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

/-- The standard geometric inputs at a single step. Additivity is
asked for equivariant quotient maps only. -/
structure Geometry (π : H →* (E →L[ℂ] E)) (a : Three) (d : MarkedCycle) : Prop where
  effective : 0 ≤ a.integral
  add : ∀ f : (CompletedTensor E (Model l) ⧸ differences A π) →L[ℂ]
      (CompletedTensor E (Model l) ⧸ I.form.ker),
    IsOpenMap f → Function.Surjective f →
    (∀ g z, f (full A π g z) = (Symplectic.target A).onQuotient I g (f z)) →
      ∃ k : MarkedCycle, 0 ≤ k ∧ a.full = a.integral + k
  smooth : a.full ≤ a.alg
  geometric : a.alg ≤ d

theorem Geometry.bounded {a : Three} {d : MarkedCycle} (h : Geometry A I π a d)
    (hp : Projects A I π) : a.bounded d := by
  obtain ⟨f,hf,ho,_,he⟩ := hp
  obtain ⟨k,hk,he'⟩ := h.add f ho hf.surjective he
  exact ⟨h.effective,he' ▸ le_add_of_nonneg_right hk,h.smooth,h.geometric⟩

end

namespace Two
open Heisenberg.TensorIdentification ActualMargins
attribute [local instance] model_poly CompletedTensor.polynormable

universe v₁ v₂ v₃ v₄

/-- One summand, with the actual defining spaces, analytic data and
standard geometric estimates on the two successive representations.
The groups and the models may depend on the summand. -/
inductive Summand (S T U : Signature) (μ : ℝ) (a b : Three) (P Q : MarkedCycle) : Prop
  | mk
    {l m n : ℕ} {G H L Y : Type*}
    [Group G] [Group H] [Group L] [Group Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
    {R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
    {u : Y → Coord U.rank} {s : L → Coord R.rank}
    {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
    [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
    {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ}
    {π : G →* (E →L[ℂ] E)} {J : Pairing E V}
    [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
    {j : G →* L} {ι : Y →* L}
    {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
    (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)
    (F : Realization.{v₁, v₂, v₃, v₄} B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀)
    (P₀ : Normalization F j ι)
    [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [BorelSpace G] [BorelSpace H] [BorelSpace L]
    [SecondCountableTopology G] [SecondCountableTopology L]
    [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
    [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]
    [ContinuousSMul ℂ E]
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter G)
    (geo : ∀ Z : Averages dh dg (χ.twist π) J B C S T U t r μ Ξ',
      Convergent d' T.kind.mult (T.kind.nu T.dim) S.dim Ξ' (χ.twist π) J →
      Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
        ((Symplectic.target B).onQuotient (Z.I.source.step 1))
        (Pairing.reduce (Z.I.source.form 1)) →
      Geometry B (Z.I.source.step 1) (χ.twist π) a P ∧
      Geometry C Z.I.left ((Symplectic.target B).onQuotient (Z.I.source.step 1)) b Q) :
    Summand S T U μ a b P Q

theorem Summand.compare {S T U : Signature} {κ : ℕ} {μ : ℝ} {a b : Three} {P Q : MarkedCycle}
    (h : Summand S T U μ a b P Q) (hs : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ) :
    a.bounded P ∧ b.bounded Q := by
  cases h with
  | mk d d' d₀ F P₀ hπ hJ hf χ geo =>
    obtain ⟨X,hX,Z,D,H⟩ := P₀.split d d' d₀ hs hμ hπ hJ hf χ
    obtain ⟨ha,hb⟩ := geo Z (by rw [(Margins.of_split hs hμ).mult]; exact H.tests.1) H.tests.2.1
    exact ⟨ha.bounded _ _ H.first,hb.bounded _ _ H.last⟩

universe w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- Geometric data on each tested real form, with its own tensor factors. -/
def Realized (h : Setup s xs q) (μ : ℝ)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → Three) : Prop :=
  ∀ i, ∀ hi : i ∈ tests s xs.sum,
    let hr := test_data h.part h.star_even hv hi
    let T : Signature := ⟨s.dual,q.1,q.2,h.src⟩
    let S : Signature := ⟨s,i.1.1,i.1.2,valid_iff.mpr ⟨hr.2.1,hr.1 ▸ h.parity⟩⟩
    let U : Signature :=
      ⟨s.dual,(finalSig s xs q).1,(finalSig s xs q).2,h.last_valid hr.1 hr.2.1⟩
    Summand.{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13} S T U μ (a i) (b i) (formula s xs q i.1 (SectionTen.source v i.2))
      (secondMap s xs q i.1 (a i).integral)

theorem theorem_10_2 (h : Setup s xs q) {μ : ℝ}
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → Three)
    (R : Realized h μ hv a b)
    (ht : (∑ i ∈ tests s xs.sum, forget (b i).integral) =
      doubleFactor s • inductionMap s.dual (kappa s xs.sum (q.1+q.2)) (forget v)) :
    ∀ i ∈ tests s xs.sum,
      (a i).agree (formula s xs q i.1 (SectionTen.source v i.2)) ∧
      (b i).agree (secondMap s xs q i.1 (a i).integral) := by
  have compare (i) (hi : i ∈ tests s xs.sum) := by
    have hr := test_data h.part h.star_even hv hi
    exact (R i hi).compare (h.split hr.1 hr.2.1) hμ
  exact SectionTen.theorem_10_2 h hμ hv a b
    (fun i hi _ ↦ (compare i hi).1) (fun i hi _ ↦ (compare i hi).2) ht

end Two
end BMSZ.Analysis.Symplectic
