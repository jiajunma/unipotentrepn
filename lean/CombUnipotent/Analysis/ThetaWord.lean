import CombUnipotent.Analysis.ThetaSimpleHead

/-!
# Testing nonzero theta lifts on a single source vector

For a simple source one may fix any nonzero source vector. It
suffices to pair it with the coordinate creation words on the
vacuum. No compact type or positivity condition is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open MeasureTheory Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open QuotientDual Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)}
  {q : CompletedTensor E (Model P.dim) →L[ℂ] Y}
  (a : CasselmanWallach P.source π)
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) {x : E} (hx : x ≠ 0)

include a s hx

theorem JointMap.word_nonzero (j : P.JointMap π σ q) :
    ∃ (d : ℕ) (i : Fin d → Fin P.dim), q (pureTensor x (word P.dim d i)) ≠ 0 := by
  have := a.poly
  have := a.separated
  have := j.separated
  have := image_topology q j.openMap j.onto
  have := (j.smooth a).poly
  have sx : (Germs.action π).Simple := ⟨nontrivial_of_ne x 0 hx,s⟩
  let b := (JointMap.openJoint j).restrict
  have hn : b.Nonzero := by
    by_contra h
    exact j.nonzero (CompletedTensor.ext _ _ fun u w ↦
      Classical.byContradiction fun e ↦ h ⟨u,w,e⟩)
  by_contra! hz
  apply hx
  apply b.separates hn sx
  let D : Submodule ℂ (Model P.dim) := LinearMap.ker (b.B x)
  have hD : algebraic P.dim ≤ D := by
    refine iSup_le fun d ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hz d i
  have hc : IsClosed (D : Set (Model P.dim)) := b.ker_closed x
  have hd : closure (algebraic P.dim : Set (Model P.dim)) ⊆ D := closure_minimal hD hc
  have hall (w : Model P.dim) : w ∈ D := hd (dense P.dim w)
  exact hall

theorem full_word :
    Nontrivial (LiftSpace P.ω π) ↔
      ∃ (d : ℕ) (i : Fin d → Fin P.dim),
        (differences P.ω π).mkQ (pureTensor x (word P.dim d i)) ≠ 0 := by
  refine ⟨fun _ ↦ (full_joint (P := P) a).word_nonzero a s hx,?_⟩
  rintro ⟨_,_,h⟩
  exact nontrivial_of_ne _ _ h

theorem integral_word {J : Pairing E Y} {dg : Measure A.G} [dg.IsHaarMeasure]
    {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
    {r : Seminorm ℂ (CompletedTensor Y (Model P.dim))} {c : ℝ}
    (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p r c) :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
      ∃ (d : ℕ) (i : Fin d → Fin P.dim), I.form.ker.mkQ (pureTensor x (word P.dim d i)) ≠ 0 := by
  refine ⟨fun _ ↦ (integral_joint I).word_nonzero a s hx,?_⟩
  rintro ⟨_,_,h⟩
  exact nontrivial_of_ne _ _ h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
