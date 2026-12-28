import CombUnipotent.Theory.WavefrontPatchInverse

/-! # Local compact representatives of actual inducing flags -/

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
    {c : ℝ≥0} {Q : Submodule ℂ V} {A : Set (Submodule ℂ V)}

theorem CompactCoordinates.choose_patch (D : CompactCoordinates C P c)
    (hq : Q ∈ flags hp N X) (ha : A ∈ 𝓝 Q) :
    ∃ p : CompactPatch C P c, p.region ⊆ A ∧ ∃ z ∈ p.domain, flagOf P (p.rep z) = Q := by
  obtain ⟨_,_,g,hg,rfl⟩ := hq
  obtain ⟨k,hk⟩ := D.transitive ⟨g,hg.form,hg.real⟩
  have e : flagOf P k = P.map g.toLinearMap := hk
  rw [← e] at ha
  obtain ⟨p,hk',he⟩ := D.patches k _ ha
  refine ⟨p,he,?_⟩
  rw [← e]
  exact p.cover k hk'

theorem CompactCoordinates.cover_flag (D : CompactCoordinates C P c)
    (p : CompactPatch C P c) (hq : Q ∈ flags hp N X) (ha : Q ∈ p.region) :
    ∃ z ∈ p.domain, flagOf P (p.rep z) = Q := by
  obtain ⟨_,_,g,hg,rfl⟩ := hq
  obtain ⟨k,hk⟩ := D.transitive ⟨g,hg.form,hg.real⟩
  have e : flagOf P k = P.map g.toLinearMap := hk
  rw [← e] at ha ⊢
  exact p.cover k ha

theorem parameter_near {K Y X : Type} [TopologicalSpace K] [TopologicalSpace Y]
    [TopologicalSpace X] {f : K → X → Y} (h : Continuous fun p : K × X ↦ f p.1 p.2)
    {k : K} {x : X} {S : Set Y} (hs : S ∈ 𝓝 (f k x)) :
    ∃ W ∈ 𝓝 k, ∀ᶠ t in 𝓝 x, ∀ a ∈ W, f a t ∈ S := by
  have hh := h.continuousAt (x := (k,x)) |>.preimage_mem_nhds hs
  rw [nhds_prod_eq] at hh
  obtain ⟨W,hW,O,hO,hw⟩ := Filter.mem_prod_iff.mp hh
  refine ⟨W,hW,?_⟩
  filter_upwards [hO] with t ht a ha
  exact hw (show (a,t) ∈ W ×ˢ O from ⟨ha,ht⟩)

theorem readAt_near (p : CompactPatch C P c) {z : realRadical C P} (hz : z ∈ p.domain)
    {x : Chart V} {S : Set (Chart (middle C P))} (hs : S ∈ 𝓝 (readAt hp (p.rep z) x)) :
    ∃ B ∈ 𝓝 (flagOf P (p.rep z)), ∀ᶠ t in 𝓝 x,
      ∀ w ∈ p.domain, flagOf P (p.rep w) ∈ B → readAt hp (p.rep w) t ∈ S := by
  obtain ⟨W,hW,hw⟩ := parameter_near (f := readAt hp) (readAt_continuous hp) hs
  obtain ⟨B,hB,hb⟩ := p.local_section z hz W hW
  refine ⟨B,hB,?_⟩
  filter_upwards [hw] with t ht w hw' hq
  exact ht (p.rep w) (hb w hw' hq)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
