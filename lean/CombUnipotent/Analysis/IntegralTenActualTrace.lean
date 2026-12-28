import CombUnipotent.Analysis.IntegralTenActualSigned

/-! # The ambient full lift pairing evaluated on the split oscillator -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace Trace
variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)
  (Z : Two.Averages dh dg π J B C S T U t r μ Ξ')
  (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))
variable [IsTopologicalAddGroup V]

theorem traced (h : Z.Matching X hsplit D) (e : Identified X Z hsplit D d Ξ) :
    ∃ P : Pairing (Full (Symplectic.source O)) (Z.I.target.Right 1),
      QuotientDual.Paired (trivialAction O)
        (Z.I.ambient D hsplit.first (laws X O j)).right P ∧
      Presents dg (coefficients π J) P
        (fun g ↦ trivialAction O (j g)) (fun y ↦ trivialAction O (ι y))
        ((Symplectic.target C).onQuotient Z.I.left) ∧
      ∀ g x v, P (trivialAction O (j g)
        ((relations (Symplectic.source O)).mkQ (X x))) (Z.I.target.projDual 1 v) =
          Z.I.target.form g x v := by
  obtain ⟨u,hs,hu⟩ := e.iso
  let T := Z.I.ambient D hsplit.first (laws X O j)
  refine ⟨(Pairing.reduce (Z.I.target.form 1)).comp u.toLinearEquiv.toLinearMap,?_,
    (Z.reverse_integral X hsplit D h).change u (fun g ↦ hu (j g)) (fun y ↦ hu (ι y)),?_⟩
  · have hp := T.paired
    constructor
    · exact hp.continuous.comp (u.continuous.prodMap continuous_id)
    · intro x hx
      exact u.injective ((hp.left _ hx).trans (map_zero u).symm)
    · intro v hv
      apply hp.right
      intro z
      obtain ⟨x,rfl⟩ := u.surjective z
      exact hv x
    · intro g x v
      exact (hp.adjoint g (u x) v).trans
        (congrArg (fun z ↦ Pairing.reduce (Z.I.target.form 1) z v) (hu g⁻¹ x).symm)
  intro g x v
  change Pairing.reduce (Z.I.target.form 1) (u (trivialFull O (j g)
    ((relations (Symplectic.source O)).mkQ (X x)))) (Z.I.target.projDual 1 v) = _
  rw [hu,hs,X.symm_apply_apply]
  exact (T.coefficient (j g) x v).trans (Z.I.direct_sum_pair D hsplit.first g x v).symm

end Trace

namespace Trace
variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousInv K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] {i : K →* L}
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

variable [ContinuousSMul ℂ E] [IsTopologicalAddGroup V]
  (χ : UnitaryCharacter L) (δ : UnitaryCharacter G)
  (Z : Two.Averages dh dg (δ.twist π) J B C S T U t r μ Ξ')

def Represented (dk : Measure K) (i : K →* L) (j : G →* L) (ι : Y →* L)
    (O : Oscillator (L × H) n) : Prop :=
  ∃ (P : Pairing (Full (Symplectic.source O)) (Z.I.target.Right 1))
      (τ : L → Z.I.target.Right 1 →L[ℂ] Z.I.target.Right 1),
    CompactAverages dk i (weighted χ.val (trivialAction O)) τ P ∧
    Presents dg (coefficients π J) P
      (fun g ↦ weighted χ.val (trivialAction O) (j g))
      (fun y ↦ weighted χ.val (trivialAction O) (ι y))
      (weighted (χ.val.comp ι) ((Symplectic.target C).onQuotient Z.I.left)) ∧
    ∀ g x v, P (weighted χ.val (trivialAction O) (j g)
      ((relations (Symplectic.source O)).mkQ (X x))) (Z.I.target.projDual 1 v) =
        δ.val g * Z.I.target.form g x v

end Trace

end BMSZ.Analysis.SectionTen.InductionStep
