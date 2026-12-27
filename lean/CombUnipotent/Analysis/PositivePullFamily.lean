import CombUnipotent.Analysis.PositivePull

/-! # Nonnegativity for any realization of the original matrix integral -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open RootDensity MeasureTheory MeasureTheory.Measure Heisenberg ActualExtension

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {A : ClassicalSpace V₀} {M : A.MatrixModel H} {a s x y : Signature} {μ : ℝ}
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]
  (D : Extension G M a)
  {G' : Type*} [Group G'] [TopologicalSpace G']
  {b c l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)

  {O : Oscillator (G' × G) l}
  (L : Control a s μ)
  {p : Seminorm ℂ E} {q : Seminorm ℂ U}
  (hA : CoeffBound (Symplectic.coefficients π J) p q (L.U ∘ D.coord))
  {P₀ : Seminorm ℂ (CompletedTensor E (Analysis.Model l))}
  {Q₀ : Seminorm ℂ (CompletedTensor U (Analysis.Model l))}
  {d₀ : ℝ}
  (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) P₀ Q₀ d₀)
  {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
  (T : Symplectic.DualPair Z D.defining O)
  (hZ : Z.space.gradingSignature = (s.p,s.q))
  {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  {B : Oscillator (G × X) b} {C : Oscillator (Y × G) c}
  {r : X → Coord (Symplectic.oppositeSignature x).rank} {u : Y → Coord y.rank}
  {X₀ : Symplectic.Defining (Symplectic.oppositeSignature x) r} {Y₀ : Symplectic.Defining y u}

include F hπ hA T hZ in
theorem positive_of_pieces (P : Pieces s a x y)
    (V : Symplectic.DualPair D.defining X₀ B) (W : Symplectic.DualPair Y₀ D.defining C)
    (hx : X₀.space.gradingSignature = (x.q,x.p)) (hy : Y₀.space.gradingSignature = (y.p,y.q)) :
    ∀ z, Nonnegative (realize I.form (CompletedTensor.conjMap f TensorIdentification.conjugation) z z) := by
  have := D.localG
  have := D.inv dg
  have := D.compact
  obtain ⟨e⟩ := T.orthogonalSum V W P hZ hx hy
  obtain ⟨χ,⟨R⟩⟩ := T.splitSource V W e
  let B₀ := (Symplectic.swap B).second.phase χ
  have h := mults P
  let S := oscillatorFamily F hπ (D.data L dg) P R hA
    (Oscillator.phaseChart χ (V.residualChart h.1)) (W.restrictChart h.2)
  have hw := D.weak L C.second.hilbert.strong S.S S.denseS (fun y ↦ S.last y y)
  exact S.positive I (D.xi L) (F.residual hπ B₀).strong C.second.hilbert.strong hw

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
