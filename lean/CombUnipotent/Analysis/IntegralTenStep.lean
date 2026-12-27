import CombUnipotent.Analysis.IntegralTenOscillator
import CombUnipotent.Analysis.IntegralTenConclusion
import CombUnipotent.Analysis.SymplecticFullAverages

/-! # Theorem 10.9 for the two actual oscillator quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

abbrev LiftSpace (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) :=
  CompletedTensor E (Model l) ⧸ differences Ω π

abbrev lift (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) (γ : UnitaryCharacter G) :=
  γ.twist (full Ω π)

variable [MeasurableSpace H] {dh : Measure H}
  {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  {J₀ : Pairing E U} {f : E →L⋆[ℂ] U}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor U (Model l))} {b : ℝ}
  {Λ : MatrixIntegral dh (coefficients π J₀) (fun h ↦ Ω.coeff (1,h)) p q b}
abbrev integralLift (Ω : Oscillator (G × H) l) (γ : UnitaryCharacter G)
    (Λ : MatrixIntegral dh (coefficients π J₀) (fun h ↦ Ω.coeff (1,h)) p q b) :=
  γ.twist ((Symplectic.target Ω).onQuotient Λ)

open RadialPolynomial
variable {n : ℕ} {c η : ℝ} {Ξ : Coord n → ℝ} {α : Type*} {a : G → Coord n}
  {geo : RadialPolynomial.Geometry a α}
variable {R : Type*} [Ring R] [Algebra ℂ R]
  {d : R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π)}
variable {Z : Type*} {ι : Z → R} {χ : Z → ℂ}
variable {D : Directions G R}
variable {K : Type*} [Group K] {i : K →* G} {A : Associated.{u} G} {v w : MarkedCycle}
  {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {xs : DualPart} {P : Paths V G J} {O : OrbitRanks V xs} {I : Set R}
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [SecondCountableTopology K] {F : Layers V (LiftSpace Ω π)}
  {γ : UnitaryCharacter G} {m : Three}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]

include dk in
theorem oscillator_step (h : Primitive A D i ι χ I P O)
    (hd : Compatible D (full Ω π) d) (hz : Infinitesimal d ι χ)
    (hγ : ∀ g, γ.val g * γ.val g = 1)
    (hD : ∀ r u v, D.curve r (u + v) = D.curve r u * D.curve r v)
    (hF : Layers.Good P i (lift Ω π γ) F)
    (hi : Continuous i)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hu : JointHowe Ω π) (hm : IrreducibleMultiplicity i (lift Ω π γ))
    (ht : A.has (lift Ω π γ) m.full) (hr : A.has (integralLift Ω γ Λ) m.integral)
    (he : m.agree v) (hv : v ≠ 0) (hf : DenseRange f)
    (hl : OscillatorLift Ω π f Λ)
    (hb : Bounded geo c η Ξ ((Symplectic.target Ω).onQuotient Λ) (Pairing.reduce Λ.form)) :
    ∃ (C : Pairing (LiftSpace Ω π) (CompletedTensor U (Model l) ⧸ Λ.form.flip.ker))
      (j : LiftSpace Ω π →L⋆[ℂ] (CompletedTensor U (Model l) ⧸ Λ.form.flip.ker)),
      DenseRange j ∧ Conclusion A v (lift Ω π γ) d I geo c η Ξ
        (weightedDual γ.val ((Symplectic.target Ω).onRight Λ)) C (realize C j) ∧
      Positive.Irreducible (fun g ↦ (integralLift Ω γ Λ g).toLinearMap) ∧
      ∃ e : LiftSpace Ω π ≃L[ℂ] (CompletedTensor E (Model l) ⧸ Λ.form.ker),
        (∀ z, e ((differences Ω π).mkQ z) = Λ.form.ker.mkQ z) ∧
        (∀ g z, e (lift Ω π γ g z) = integralLift Ω γ Λ g (e z)) := by
  have hc' : Continuous (fun k ↦ (i k)⁻¹) := by
    simpa only [Function.comp_def,map_inv] using hi.comp continuous_inv
  have hs (x) : Continuous fun k ↦ lift Ω π γ (i k)⁻¹ x :=
    (γ.cont.comp hc').smul (Symplectic.full_strong π Ω hc' x)
  have ht' := relations_closed (fun a ↦ CompletedTensor.map (π a) (Symplectic.source Ω a))
  have : IsClosed (differences Ω π : Set (CompletedTensor E (Model l))) := ht'
  have : IsClosed (Λ.form.ker : Set (CompletedTensor E (Model l))) :=
    Pairing.closed_kernel Λ.continuous_form
  have : PolynormableSpace ℂ (LiftSpace Ω π) := polynormable_quotient (differences Ω π)
  have : FirstCountableTopology (LiftSpace Ω π) := first_quotient (differences Ω π)
  have : T2Space (LiftSpace Ω π) :=
    inferInstanceAs (T2Space (CompletedTensor E (Model l) ⧸ differences Ω π))
  have hc : @CompleteSpace (LiftSpace Ω π) (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (differences Ω π).toAddSubgroup
  obtain ⟨L,hL,ho,hlq,hg⟩ := hl.projects
  obtain ⟨j,hj,hb',_⟩ := realized_quotient hl hf
  have heq : ∀ g x, L (lift Ω π γ g x) = integralLift Ω γ Λ g (L x) := by
    intro g x
    change L (γ.val g • (full Ω π g x)) = γ.val g • (Symplectic.target Ω).onQuotient Λ g (L x)
    exact (map_smul L (γ.val g) (full Ω π g x)).trans
      (congrArg (γ.val g • ·) (hg g x))
  have bp := weighted_paired γ.val (QuotientDual.paired (Symplectic.target Ω) Λ)
  have bg := (γ.bounded _ _).mpr hb
  obtain ⟨hh,hi,e,ef,eg⟩ := theorem_10_9 (t := lift Ω π γ) (r := integralLift Ω γ Λ)
    (dk := dk) hc hs hsep h (hd.twist γ hγ hD) hz
    hF ((full_howe hu).twist γ) hm ht hr he hv ho hL.surjective heq (twist_unitary γ hb') bp bg
  exact ⟨_,j.comp L,hj.comp hL.surjective.denseRange j.continuous,hh,hi,e,
    fun x ↦ (ef _).trans (hlq x),eg⟩

end InductionStep

end BMSZ.Analysis.SectionTen
