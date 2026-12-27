import CombUnipotent.Analysis.PositiveOscillatorSplit
import CombUnipotent.Analysis.SymplecticProjection

/-! # One and the same equivariant quotient and invariant form -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Heisenberg Heisenberg.TensorIdentification CompletedTensor

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G] {dg : Measure G} {l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {J : Pairing E U}
  {P : Seminorm ℂ (CompletedTensor E (Model l))}
  {Q : Seminorm ℂ (CompletedTensor U (Model l))} {c : ℝ}

/-- The concrete oscillator and source representation determine the action,
the open equivariant projection and the normalization of the quotient form. -/
structure OscillatorLift (O : Oscillator (G' × G) l) (π : G →* (E →L[ℂ] E))
    (f : E →L⋆[ℂ] U)
    (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) P Q c) :
    Prop where
  projects : Symplectic.Projects O I π
  kernel : (realize I.form (conjMap f conjugation)).ker = I.form.ker
  form : ∃ H₀ : Form (CompletedTensor E (Model l) ⧸ I.form.ker),
    UnitaryForm (fun h ↦ (Symplectic.target O).onQuotient I h) H₀ ∧
    (∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap f conjugation x)) ∧
    ∀ x y x' y', H₀ (I.form.ker.mkQ (pureTensor x y)) (I.form.ker.mkQ (pureTensor x' y')) =
      ∫ g, J (π g x') (f x) * O.coeff (1,g) y' (bar y) ∂dg

variable {O : Oscillator (G' × G) l} {π : G →* (E →L[ℂ] E)} {f : E →L⋆[ℂ] U}
  {I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) P Q c}

theorem OscillatorLift.ofForm [MeasurableMul G] [dg.IsMulRightInvariant]
    (hk : (realize I.form (conjMap f conjugation)).ker = I.form.ker)
    {H₀ : Form (CompletedTensor E (Model l) ⧸ I.form.ker)}
    (hu : UnitaryForm (fun h ↦ (Symplectic.target O).onQuotient I h) H₀)
    (he : ∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap f conjugation x)) :
    OscillatorLift O π f I := by
  refine ⟨Symplectic.project_input O I,hk,H₀,hu,he,?_⟩
  intro x y x' y'
  rw [he,conjMap_pure,I.formula]
  rfl

end BMSZ.Analysis.Positive
