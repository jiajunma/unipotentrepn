import CombUnipotent.Theory.WavefrontKRestrict

/-! # One nonempty patch gives the global compact quotient coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

/-- The translated section uses the original logarithmic derivative.
No rescaling of the quotient measure occurs. -/
def CompactPatch.translate (p : CompactPatch C P c) (k : C.compactGroup)
    (A : Set (Submodule ℂ V)) (h : IsOpen A)
    (e : ∀ g : C.compactGroup, flagOf P (k*g) ∈ A → flagOf P g ∈ p.region) :
    CompactPatch C P c where
  region := A
  open_region := h
  domain := p.slice k A
  open_domain := p.open_slice k h
  rep := fun z ↦ k * p.rep z
  measurable := measurable_const.mul p.measurable
  velocity := p.velocity
  differential _ hz := (p.differential _ hz.1).left k
  measurable_jacobian := p.measurable_jacobian
  flag _ hz := hz.2
  injective := fun _ hz _ hw a ↦ p.injective hz.1 hw.1 ((flagOf_mul_iff _ _ _).mp a)
  cover g hg := by
    have h₁ : flagOf P (k * (k⁻¹*g)) ∈ A := by rwa [mul_inv_cancel_left]
    obtain ⟨z,hz,he⟩ := p.cover _ (e _ h₁)
    have h₂ : flagOf P (k * p.rep z) = flagOf P g :=
      ((flagOf_mul_iff k _ _).mpr he).trans (by rw [mul_inv_cancel_left])
    exact ⟨z,⟨hz,h₂.symm ▸ hg⟩,h₂⟩
  local_section z hz W hw := by
    obtain ⟨B,hB,hb⟩ := p.local_section z hz.1 _ ((continuous_const.mul continuous_id).continuousAt hw)
    obtain ⟨U,hU,hu⟩ := flagOf_local k (p.rep z) hB
    exact ⟨U,hU,fun t ht he ↦ hb t ht.1 (hu (p.rep t) he)⟩
  quotient := p.quotient_slice k h e

theorem CompactCoordinates.of_patch (hp : Isotropic C P) (p : CompactPatch C P c)
    {l : C.compactGroup} (h : flagOf P l ∈ p.region) : CompactCoordinates C P c := by
  refine ⟨flagOf_transitive hp,?_⟩
  intro k A hA
  obtain ⟨B,hB,hb⟩ := flagOf_local (k*l⁻¹) l (p.open_region.mem_nhds h)
  rw [inv_mul_cancel_right] at hB
  obtain ⟨O,ho,hopen,hmem⟩ := mem_nhds_iff.mp (inter_mem hA hB)
  have e : ∀ g : C.compactGroup, flagOf P (k*l⁻¹*g) ∈ O → flagOf P g ∈ p.region :=
    fun g hg ↦ hb g (ho hg).2
  exact ⟨p.translate (k*l⁻¹) O hopen e,hmem,fun _ u ↦ (ho u).1⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
