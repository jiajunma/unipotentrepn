import CombUnipotent.Analysis.NativeClosure

/-!
# The corrected first lift in JAMS, Proposition 6.12

The exponent is attached to the chosen witness of convergence. The
numerical bound is independent of the seminorms in the integral estimate.
This stronger version also includes the full lift, using the length
assertion of [How89]. NativeFirstLift proves the paper assertion
for both integral radicals without this input.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Symplectic.Two ActualMargins

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c μ : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q c)
  (b : Contragredient P.source π σ J)

/-- The projection, the nondegenerate pairing and the corrected bound
are independent of the presentation of the continuous integral. -/
theorem prescribed_bound (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hD : 0 < first S.sig A.sig μ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Projects P.ω I π ∧
    QuotientDual.Paired ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  obtain ⟨_, _, _, K, _, _, _, hK⟩ := P.model.quotient P.dual (A.native.haar dg)
    S.native.hc A.native.hc hD S.native.geometry hπ (pairing hb) hb
  refine ⟨project_input P.ω I, QuotientDual.paired _ _, ?_⟩
  rw [quotient_bound_iff _ _ _ S.native.hc.pos] at hK ⊢
  rwa [I.unique _ K.continuous_form K.formula] at hK

include b

/-- The second full lift uses the conjugate of the given contragredient.
Neither the source nor its contragredient is assumed unitary. -/
theorem dual_of_length (hl : P.ThetaLength) :
    CasselmanWallach P.target (full P.ω π) ∧
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) := by
  have h := P.closure_iff_length.mpr hl
  have a := P.full_of_closure h b.left
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  exact ⟨a, P.dual_of_full I b a (P.full_of_closure h b.right.conjugate)
    (project_input P.ω I) (QuotientDual.paired _ _)⟩

/-- Corrected Proposition 6.12 for every convergence exponent and every
extension of the prescribed integral, relative to [How89] for this pair. -/
theorem proposition_6_12 [LocalAssumptions P.howeData] (hD : 0 < first S.sig A.sig μ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    CasselmanWallach P.target (full P.ω π) ∧ Projects P.ω I π ∧
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) ∧
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨hp, _, hm⟩ := P.prescribed_bound I b.left.strong hD hb
  obtain ⟨ha, hd⟩ := P.dual_of_length I b
    (P.registered_length (D := P.howeData) ((P.howe_scope _).mpr rfl))
  exact ⟨ha, hp, hd, hm⟩

/-- Start at Definition 6.9. This produces the extension, the full
projection and the contragredient with the *same* integral and witness. -/
theorem lift_of_convergent [LocalAssumptions P.howeData] (m : Measure A.G) [m.IsHaarMeasure]
    (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile π J) :
    CasselmanWallach P.target (full P.ω π) ∧
    ∃ η, 0 < first S.sig A.sig η ∧
      Bounded A.native.geometry A.sig.kind.mult η A.native.profile π J ∧
      ∃ r s d, ∃ L : MatrixIntegral m (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s d,
        0 < d ∧ Projects P.ω L π ∧
        Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
          ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig η) S.native.profile
          ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form) := by
  obtain ⟨η, hD, hb, r, s, d, L, hd, _⟩ := P.integral m b.left.strong h
  obtain ⟨ha, hp, hf⟩ := P.proposition_6_12 L b hD hb
  exact ⟨ha, η, hD, hb, r, s, d, L, hd, hp, hf⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
