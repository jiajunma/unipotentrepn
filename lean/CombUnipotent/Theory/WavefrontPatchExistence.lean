import CombUnipotent.Theory.WavefrontPatchWindow

/-! # Shrinking at a chosen top flag to one product of coordinate patches -/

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

variable {hp : Isotropic C P} {Q : Submodule ℂ V} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
    {M : Orbital hp.adapted.space ys}
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb

theorem patch_window (D : CompactCoordinates C P c) (L : OrbitalCoordinates M)
    (hq : Q ∈ flags hp N T) (ha : A ∈ 𝓝 Q)
    (hu : ∀ᶠ x in 𝓝 (chart T), x ∈ stratum (RealClasses.ofMatrix ht hc) →
      ∃! R, R ∈ flags hp N (chart.symm x) ∧ R ∈ A) :
    ∃ W : PatchWindow hp N (RealClasses.ofMatrix hN hn) (RealClasses.ofMatrix ht hc) A c,
      chart T ∈ W.target := by
  let u := RealClasses.ofMatrix hN hn
  let v := RealClasses.ofMatrix ht hc
  obtain ⟨p,he,z,hz,hz'⟩ := D.choose_patch hp hq ha
  have hg : flagOf P (p.rep z) ∈ flags hp N (chart.symm (chart T)) := by
    rwa [hz',LinearEquiv.symm_apply_apply]
  obtain ⟨m,hm⟩ := L.patches u _ (planePoint_resolve hp hN hn (p.rep z) hg).1
  let S := {x | x ∈ stratum u → x ∈ m.coord '' m.domain}
  obtain ⟨B,hB,hb'⟩ := readAt_near hp p hz (x := chart T) (S := S) hm
  rw [hz'] at hB
  have hp' : p.region ∈ 𝓝 Q := p.open_region.mem_nhds (hz' ▸ p.flag z hz)
  have hf := (finite hp hs hk hd hb hN (fun i ↦ (hn i).le) ht hc).1
  obtain ⟨U,hU,_,_,O,hO,hO',hR⟩ := inverse_near ht hc hf hq (inter_mem hp' hB)
  have hw : window v ∈ 𝓝 (chart T) := isolate ht hc
  have hr := inter_mem hw (inter_mem (hO.mem_nhds hO') (inter_mem hu hb'))
  obtain ⟨W,hW,hW',hT⟩ := mem_nhds_iff.mp hr
  refine ⟨⟨p,he,m,W,hW',fun x hx ↦ class_of_flag hp hs hk hb hN hn (hW hx).1,
    fun _ hx ↦ (hW hx).2.2.1,?_⟩,hT⟩
  intro x hx tx
  obtain ⟨R,⟨h₁,h₂⟩,_⟩ := hR x (hW hx).2.1 tx
  obtain ⟨w,hw,hw'⟩ := D.cover_flag hp p h₁ (hU h₂).1
  have hf' : flagOf P (p.rep w) ∈ flags hp N (chart.symm x) := hw'.symm ▸ h₁
  refine ⟨w,hw,hf',?_⟩
  have h : readAt hp (p.rep w) x ∈ S := (hW hx).2.2.2 w hw (hw'.symm ▸ (hU h₂).2)
  exact h (planePoint_resolve hp hN hn (p.rep w) hf').1

end BMSZ.Theory.WavefrontRow.Incidence.Germs
