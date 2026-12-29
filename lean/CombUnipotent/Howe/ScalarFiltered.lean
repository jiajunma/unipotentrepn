import CombUnipotent.Howe.ScalarPresentation
import CombUnipotent.Analysis.ThetaGood

/-!
# Good filtrations for the full scalar quotients

Use the image of the native filtration under the comparison of
completed tensors. This includes the zero quotient.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Symplectic Analysis.QuotientDual ClassicalGroup
open GoodCoinvariant InducedUnitary Analysis.SectionTen.Moment

attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {S R : ClassicalGroup} (W : Standard R S)

/-- A matrix-source comparison transports the full filtration, even when
the scalar quotient is zero. Only the operator equality is needed. -/
theorem filtered_of_matrix (P : SchrödingerPair R S.linearPart)
    (e : Model P.dim ≃L[ℂ] Model W.l)
    (he : ∀ g k x, e ((P.ω.atPoint (g,S.native.cover.proj k)).op x) =
      (W.Ω.atPoint (g,k)).op (e x)) : Filtered W.cover (full W) := by
  obtain ⟨i,hi⟩ := matrix_presentation W P e he
  let π := operators (scalar S.linearPart)
  have a : CasselmanWallach P.source π := scalar_cw S.linear_cover
  have := a.poly
  have := a.count
  have b := P.full_smooth π
  have := b.poly
  have : T2Space (CompletedTensor (scalar S.linearPart).V (Model P.dim) ⧸
    Positive.Target.rel π (Symplectic.source P.ω)) := b.separated
  have c : CasselmanWallach W.cover (operators (full W)) := full_smooth W P e he
  have := c.poly
  have := separating (X := CompletedTensor (scalar S.linearPart).V (Model P.dim) ⧸
    Positive.Target.rel π (Symplectic.source P.ω))
  have := separating (X := (full W).V)
  obtain ⟨F,hF⟩ := P.full_good a
  obtain ⟨G,hG,_⟩ := hF.image (r := operators (full W)) b.admits.strong
    b.admits.average i.toContinuousLinearMap i.surjective hi
  exact ⟨G,hG⟩

theorem full_filtered (h : Appearing S.sig R.sig) : Filtered W.cover (full W) := by
  obtain ⟨P,e,he⟩ := matrix_comparison W h
  exact filtered_of_matrix W P e he

/-- The original quotient filtration descends to every open quotient. -/
theorem closed_of_filtered (hf : Filtered W.cover (full W)) : (restricted W).Closed := by
  intro X hx F hi Y hy
  obtain rfl : X = scalar S := hx
  obtain ⟨i,hi⟩ := hi
  have q := from_tensor W F i hi Y hy
  exact ⟨q,quotient_filtered W hf Y q⟩

theorem restricted_closed (h : Appearing S.sig R.sig) : (restricted W).Closed :=
  closed_of_filtered W (full_filtered W h)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
