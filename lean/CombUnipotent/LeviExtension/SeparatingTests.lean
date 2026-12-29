import CombUnipotent.LeviExtension.Presentation

/-! # Independence from the separating family in a finite rank trace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open GoodIntegral.OscillatorChoice.Rallis.CW.Images
open MeasureTheory Filter Topology
open scoped Classical


variable {G I J : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
  {π : Theory.Action G} {f : G → ℂ}
  [Fintype I] [Fintype J] {v : I → π.V} {d : I → π.V →L[ℂ] ℂ}
  {S : Set (π.V →L[ℂ] ℂ)}
  (hs : ∀ x, (∀ L ∈ S, L x = 0) → x = 0)
  (p : ∀ x, ∀ L ∈ S, (∫ g, f g * L (π.act g x) ∂μ) = ∑ i, d i x * L (v i))

include hs p

/-- On a separating family, the weak scalar identity determines
a convolution value whenever one exists. -/
theorem value_on_probes (x y : π.V)
    (hy : ∀ L : π.V →L[ℂ] ℂ, L y = ∫ g, f g * L (π.act g x) ∂μ) :
    presentation v d x = y := by
  apply sub_eq_zero.mp
  apply hs
  intro L hl
  rw [map_sub,hy,p _ L hl,presentation_apply,map_sum]
  simp only [map_smul,smul_eq_mul,sub_self]

variable (a : ∀ x : π.V, ∃ y : π.V, ∀ L : π.V →L[ℂ] ℂ,
  L y = ∫ g, f g * L (π.act g x) ∂μ)

include a

/-- The scalar identity holds for all probes, even if it was
originally established only on evaluations in a compact picture. -/
theorem all_probes (x : π.V) (L : π.V →L[ℂ] ℂ) :
    L (presentation v d x) = ∫ g, f g * L (π.act g x) ∂μ := by
  obtain ⟨y,hy⟩ := a x
  rw [value_on_probes hs p x y hy,hy]

/-- Two finite presentations with unrelated index sets and unrelated
separating probes give the same operator and the same scalar trace. -/
theorem presentation_independent {w : J → π.V} {e : J → π.V →L[ℂ] ℂ}
    {Q : Set (π.V →L[ℂ] ℂ)} (hq : ∀ x, (∀ L ∈ Q, L x = 0) → x = 0)
    (t : ∀ x, ∀ L ∈ Q, (∫ g, f g * L (π.act g x) ∂μ) = ∑ j, e j x * L (w j)) :
    presentation v d = presentation w e ∧ ∑ i, d i (v i) = ∑ j, e j (w j) := by
  have h : presentation v d = presentation w e :=
    ContinuousLinearMap.ext fun x ↦ value_on_probes hs p x _ (all_probes hq t a x)
  exact ⟨h,by rw [← presentation_trace,← presentation_trace,h]⟩

end BMSZ.Theory.LeviExtension
