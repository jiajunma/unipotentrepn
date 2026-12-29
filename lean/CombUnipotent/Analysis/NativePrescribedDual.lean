import CombUnipotent.Analysis.NativeMatchingLift
import CombUnipotent.Analysis.NativePositiveExponent
import CombUnipotent.Analysis.NativeFirstLift

/-!
# JAMS Theorem 6.15 for an independently prescribed contragredient

Keep the dual, the pairing, the Haar measure and both radical quotients
fixed. The invariant source form used on the common domain may depend
on the overconvergence estimate.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open MeasureTheory RootDensity Symplectic Heisenberg Heisenberg.TensorIdentification QuotientDual
open BMSZ.Analysis.Positive Symplectic.Two ActualMargins

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (b : Contragredient P.source π σ J)
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (h : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J)

include b hs h ho

/-- Identify the continuous invariant form on a dense set using the
given integral and the vectors representing the source inner product. -/
theorem unitary_matching_form :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧
      ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K ∧ ∀ u v,
        K (I.form.ker.mkQ (Matching.tensor F J (Model P.dim) u))
          (I.form.ker.mkQ (Matching.tensor F J (Model P.dim) v)) =
        I.form (Matching.tensor F J (Model P.dim) v)
          (CompletedTensor.conjMap (Matching.second F J) conjugation u) := by
  have := b.left.poly
  obtain ⟨F,U,hb⟩ := b.unitary_diagonal dg S hs h ho
  obtain ⟨r,hr,hm⟩ := P.oscillator_diagonal
  have hd := Matching.pure_majorant I hb (a := conjugation) hr hm
  exact ⟨F,U,Matching.descend_lift b.pairing U I (b.first_dense U) (b.second_dense U)
    hd (P.positive_matching I b hs ho U)⟩

/-- JAMS 6.15 on the original left quotient for every integral in 6.11. -/
theorem unitary_prescribed_dual :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K := by
  obtain ⟨_,_,K,hK,_⟩ := P.unitary_matching_form I b hs h ho
  exact ⟨K,hK⟩

/-- Joint form of corrected JAMS 6.12 and 6.15. One integral works for
every ordinary convergence witness and for the unitary structure. -/
theorem unitary_contragredient (m : Measure A.G) [m.IsHaarMeasure] :
    ∃ r s d, ∃ L : MatrixIntegral m (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s d,
      0 < d ∧ Projects P.ω L π ∧
      Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
        ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
      (∀ μ, 0 < first S.sig A.sig μ →
        Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J →
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
          ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form)) ∧
      ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient L t) K := by
  obtain ⟨_,_,_,r,s,d,L,hd,hp,hb,_⟩ := P.convergent_quotient b m ho.ordinary
  exact ⟨r,s,d,L,hd,hp,hb,fun _ hD hc ↦ (P.proposition_6_12_intrinsic L b hD hc).2.2,
    P.unitary_prescribed_dual L b hs h ho⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
