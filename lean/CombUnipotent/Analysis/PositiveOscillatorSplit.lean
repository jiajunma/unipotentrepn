import CombUnipotent.Analysis.PositiveRestriction

/-! # Deriving the smooth family of Theorem 6.15 from the three oscillator actions -/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity ActualExtension MeasureTheory Heisenberg Heisenberg.TensorIdentification

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {b c l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (I : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)
  {O : Oscillator (G' × G) l} {B : Oscillator G b} {C : Oscillator G c}

def UnitaryForm.residual (I : UnitaryForm (fun g ↦ π g) (realize J f))
    (hπ : ∀ x, Continuous fun g ↦ π g x) (B : Oscillator G b) :=
  HilbertTensor.bridge (I.bridge hπ).act B.hilbert.act (I.bridge hπ).strong B.hilbert.strong

theorem UnitaryForm.residual_coeff (B : Oscillator G b) (x x' : E) (z z' : Model b) (g : G) :
    coeff (I.residual hπ B).act
      (HilbertTensor.includeVector (I.space.embed x) (wave z))
      (HilbertTensor.includeVector (I.space.embed x') (wave z')) g =
    Symplectic.coefficients π J g x' (f x) * B.coeff g z' (bar z) := by
  unfold residual
  rw [HilbertTensor.coefficient,I.coeff_eq,B.wave_coeff]
  rfl

variable [MeasurableSpace G] [OpensMeasurableSpace G] {dg : Measure G}
  {s a x y : Signature} {μ : ℝ}
  {K₀ K₁ : Type*} [TopologicalSpace K₀] [CompactSpace K₀]
  [TopologicalSpace K₁] [CompactSpace K₁]
  {p : Seminorm ℂ E} {q : Seminorm ℂ U}

def oscillatorFamily (I : UnitaryForm (fun g ↦ π g) (realize J f))
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (D : Data dg a.kind a.rank a.dim s.dim μ) (P : Pieces s a x y)
    (R : Oscillator.Restriction O B C)
    (hA : CoeffBound (Symplectic.coefficients π J) p q (D.U ∘ D.T.coord))
    (X : OscillatorChart K₀ b B.coeff x.kind.mult a.dim x.dim D.T.coord (fun _ ↦ (0 : Coord 0)))
    (Y : OscillatorChart K₁ c C.coeff y.kind.mult (linearSource a).dim y.dim D.T.coord
      (fun _ ↦ (0 : Coord 0))) :
    SmoothFamily D (I.residual hπ B).act C.hilbert.act E (Model b)
      (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) f conjugation := by
  refine SmoothFamily.ofPieces D P (I.residual hπ B).strong C.hilbert.strong
    (LinearMap.range wave) id denseRange_id id smoothWave.symm denseRange_id
    smoothWave.symm.surjective.denseRange (SchwartzMap.toLpCLM ℂ ℂ 2 volume) wave_dense
    smoothWave_inv R.e.toContinuousLinearMap R.e.surjective.denseRange
    (fun x z ↦ HilbertTensor.includeVector (I.space.embed x) (wave z))
    (fun g z z' ↦ B.coeff g z' (bar z)) (I.residual_coeff hπ B) ?_ hA
    X.op Y.op X.cont Y.cont ?_ ?_
  · intro z z' y y' g
    have he := R.coeff g z z' (smoothWave.symm y) (smoothWave.symm y')
    rwa [smoothWave_inv,smoothWave_inv] at he
  · exact fun z z' ↦ ⟨X.u z',X.v (bar z),fun g ↦ X.model g z' (bar z)⟩
  · intro y y'
    refine ⟨Y.u (smoothWave.symm y'),Y.v (bar (smoothWave.symm y)),fun g ↦ ?_⟩
    have he := C.wave_coeff (smoothWave.symm y) (smoothWave.symm y') g
    rw [smoothWave_inv,smoothWave_inv] at he
    rw [he]
    exact Y.model _ _ _

end BMSZ.Analysis.Positive
