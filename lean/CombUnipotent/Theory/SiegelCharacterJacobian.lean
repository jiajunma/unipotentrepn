import CombUnipotent.Theory.SiegelCharacterStar

/-! # The two section factors and the compact Jacobian -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

open MeasureTheory
open scoped NNReal ENNReal

theorem product (ψ : p.large →* ℂ) (t : p.large) :
    p.char ψ t * p.char (reciprocal ψ) t =
      (‖p.char ψ t * p.char (reciprocal ψ) t‖ : ℂ) := by
  rw [NativePlane.char,NativePlane.char,p.forms.induce_product _ _ _ p.paper,
    Complex.norm_real,Real.norm_eq_abs,modulus,abs_abs]

/-- The multiplier identity and the decomposition refer to the same
measurable change of representatives. -/
theorem jacobian {ψ : p.large →* ℂ} (hψ : Continuous ψ) (g : R.G) :
    ∃ b : Change R.dk, ∃ t : R.native.K → p.large, ∀ k : R.native.K,
      R.native.K.subtype k * g = (t k).val * R.native.K.subtype (b.move k) ∧
      p.char ψ (t k) * p.char (reciprocal ψ) (t k) = (b.jac k : ℂ) := by
  let d : Measure p.large := Measure.haar
  let : SecondCountableTopology p.large :=
    inferInstanceAs (SecondCountableTopology (p.large : Set R.G))
  let : MeasurableSpace (R.G ⧸ p.large) := _root_.borel _
  have : BorelSpace (R.G ⧸ p.large) := ⟨rfl⟩
  have : T2Space (R.G ⧸ p.large) := Iwasawa.hausdorff p.closed_large
  have : R.dg.IsMulRightInvariant := R.right
  have hc : Continuous (reciprocal ψ) := hψ.comp continuous_inv
  obtain ⟨δ,hδ,he⟩ := Iwasawa.canonical (c := p.char ψ * p.char (reciprocal ψ))
    p.closed_large continuous_subtypeVal p.decompose ((p.char_cont hψ).mul (p.char_cont hc))
  have hm : Iwasawa.Modulus δ d := by
    intro t u hu
    rw [he]
    exact p.haar d ψ t u hu
  let M := hδ.model hm R.dk R.dg
  obtain ⟨b,hb⟩ := M.jacobian g
  let t := fun k ↦ (⟨_,(M.quotient _ _).mp (hb k).1.symm⟩ : p.large)
  refine ⟨b,t,fun k ↦ ?_⟩
  have hf : R.native.K.subtype k * g = (t k).val * R.native.K.subtype (b.move k) :=
    (inv_mul_cancel_right _ _).symm
  refine ⟨hf,?_⟩
  rw [(hb k).2,hf,M.covariant _ (t k).prop,M.one,mul_one,he]
  exact product p ψ (t k)

end BMSZ.Theory.SiegelCharacter
