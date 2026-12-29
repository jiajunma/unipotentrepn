import CombUnipotent.Analysis.NativeSourceGeneration
import CombUnipotent.Analysis.NativeFullAdmissible
import CombUnipotent.Analysis.NativeChainQuotient

/-! # Ascending chains in the compact finite module of an ordinary full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment
open Fock Fock.Analytic Fock.Schrodinger Heisenberg Symplectic

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right
  Two.model_poly CompletedTensor.polynormable polynormable_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

/-- A fixed compact finite source vector gives a Noetherian image of
the polynomial oscillator under the target trace action. -/
theorem fixed_noetherian {ι : Type} (φ : Pol ι →ₗ[ℂ] Model P.dim)
    {d : Coordinate S.V → Module.End ℂ (Pol ι)}
    (ht : CompactTypes A.dk φ ((rightAction P.ω).comp A.native.K.subtype) d)
    (D : Differential (S.native.paths P.target.finite) (full P.ω π))
    (hd : ∀ u p x, D.act u (Analytic.pure P.ω π (φ p) x) =
      Analytic.pure P.ω π (φ (d u p)) x)
    (a : SmoothModerate A π) (x : E) (hx : x ∈ finiteSpace A.native.K.subtype π) :
    NoetherianAction D.act (LinearMap.range ((polynomial P.ω π φ).flip x)) := by
  have hr := finite_reproduced A.dk A.native.K.subtype π x
    ((a.strong x).comp continuous_subtypeVal) hx
  obtain ⟨U, hU, hu⟩ := fix_of_reproduced P.ω π ht hr
  exact hU.range ((polynomial P.ω π φ).flip x) (fun u p ↦ hd u p x) hu

theorem full_noetherian (a : CasselmanWallach P.source π) :
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω π),
      NoetherianAction D.act (finiteSpace S.native.K.subtype (full P.ω π)) := by
  have := a.poly
  have := a.count
  have h := P.full_smooth π
  have : T2Space (Lift P.ω π) := h.separated
  have : FirstCountableTopology (Lift P.ω π) := h.count
  have : BaireSpace (Lift P.ω π) := baire_of_complete h.complete
  obtain ⟨ι, hi, α, β, R, φ, C, ho, hφi, hφd, h1, hφ⟩ := P.polynomial_model
  have hK := P.polynomial_orbits (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ
  obtain ⟨B, hB⟩ := a.length
  obtain ⟨s, hs, gen⟩ := source_generators P.ω π (φ := φ) hB (coordinates_surjective A.space)
    (fun p ↦ (hK p).1.2) (P.transfer_source C ho hφ B)
  obtain ⟨D, hd⟩ := P.transfer_target C ho hφ π
  let U := ⨆ x ∈ s, LinearMap.range ((polynomial P.ω π φ).flip x)
  have he : finiteSpace S.native.K.subtype (full P.ω π) = U := by
    apply le_antisymm
    · exact finite_in_subspace P.ω π hφd a.toSmoothModerate.compact_dense
        (fun y ↦ (h.strong y).comp continuous_subtypeVal) (P.full_admissible a)
        (fun p ↦ (hK p).2.1) (fun p ↦ (hK p).2.2) U gen
    refine iSup₂_le ?_
    intro x _
    rintro _ ⟨p, rfl⟩
    exact finite_pure P.ω π (hK p).2.1 x
  refine ⟨D, ?_⟩
  rw [he]
  have ht := P.source_types C ho hφi h1 hφ
  exact NoetherianAction.finite_sum s _ (fun x hx ↦
    P.fixed_noetherian φ ht D hd a.toSmoothModerate x (hs hx))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
