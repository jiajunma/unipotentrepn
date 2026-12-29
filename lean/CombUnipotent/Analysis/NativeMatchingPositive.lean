import CombUnipotent.Analysis.NativeMatchingIntegral

/-! # Positivity on the common domain, with the original right tensor space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory QuotientDual Symplectic Heisenberg BMSZ.Analysis.Positive

variable {S A : ClassicalGroup} {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V} {F : Form E}

theorem Overconvergent.matching (ho : Overconvergent S A π J)
    (b : QuotientDual.Paired π σ J) (U : UnitaryForm (fun g ↦ π g) F) :
    Overconvergent S A (Matching.action b U) (Matching.restricted F J) := by
  obtain ⟨μ,hm,Φ,p,q,hΦ,hb,hp,hq,h⟩ := ho
  exact ⟨μ,hm,Φ,p.comp (Matching.first F J).toLinearMap,q,hΦ,hb,
    hp.comp (Matching.first F J).continuous,hq,fun g x v ↦ h g (Matching.first F J x) v⟩

variable (P : SchrödingerPair S A)
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)

theorem SchrödingerPair.positive_matching (b : Contragredient P.source π σ J)
    (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (ho : Overconvergent S A π J) (U : UnitaryForm (fun g ↦ π g) F) :
    OscillatorLift P.ω (Matching.action b.pairing U) (Matching.second F J)
      (Matching.pull b.pairing U I) :=
  P.positive _ hs (ho.matching b.pairing U)
    (Matching.strong b.pairing U b.left.strong b.right.strong)
    (b.second_dense U) (Matching.restricted_unitary b.pairing U)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
