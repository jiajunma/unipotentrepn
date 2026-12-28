import CombUnipotent.Theory.WavefrontLocalKRead

/-! # A regular flag section with an ambient inverse near each chosen representative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)
  {k : realRadical C P → C.compactGroup}
  (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)))
  (h₀ : k 0 = 1)
  (hd : ∀ v, fderiv ℝ (fun t ↦ compactMatrix (k t)) 0 v = compactLift C P v)

structure FlagReading (hp : Isotropic C P) (k : realRadical C P → C.compactGroup) where
  domain : Set (realRadical C P)
  open_domain : IsOpen domain
  zero_mem : (0 : realRadical C P) ∈ domain
  regular : ∀ z ∈ domain, projectedDet hp k z ≠ 0
  read : Chart V → realRadical C P
  smooth : ∀ z ∈ domain, DifferentiableAt ℝ read (compactMatrix (k z))
  local_iff : ∀ z ∈ domain, ∀ᶠ g in 𝓝 (k z), ∀ t ∈ domain,
    flagOf P g = flagOf P (k t) ↔ read (compactMatrix g) = t

include hg h₀ hd in
theorem flag_reading : Nonempty (FlagReading hp k) := by
  obtain ⟨r,_,hs,he⟩ := compact_read hp hg h₀ hd
  obtain ⟨A,hA,T,hT,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨B,hB,ho,hm⟩ := mem_nhds_iff.mp hA
  have hc := (compactPath_continuous hg).tendsto 0
  rw [h₀] at hc
  have hr : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ r (compactMatrix (k z)) := by
    have he' := hs.eventually (by simp)
    exact (((compact_embedding C).continuous.tendsto _).comp hc |>.eventually he').mono
      fun _ he'' ↦ he''.differentiableAt one_ne_zero
  have ha := ((hc.eventually (ho.mem_nhds hm)).and (Eventually.and hr
    (projectedDet_near hp hg h₀ hd))).and (show ∀ᶠ z in 𝓝 0, z ∈ T from hT)
  obtain ⟨D,hD,hO,h₀'⟩ := mem_nhds_iff.mp ha
  refine ⟨⟨D,hO,h₀',fun _ hz ↦ (hD hz).1.2.2,r,fun _ hz ↦ (hD hz).1.2.1,?_⟩⟩
  intro z hz
  filter_upwards [ho.mem_nhds (hD hz).1.1] with g hg' t ht
  exact h (show (g,t) ∈ A ×ˢ T from ⟨hB hg',(hD ht).2⟩)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
