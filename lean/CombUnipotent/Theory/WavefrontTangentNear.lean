import CombUnipotent.Theory.WavefrontTangentFlags

/-! # Small real parabolic conjugators along the actual nilradical -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup group_sigmaCompact flagTopology

variable {hp : Isotropic C P}
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (hx : X ∈ hp.realInductionSet N)
    (ht : HasColumns X (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb hN hn hx ht

theorem parabolic_near {W : Set C.realGroup} (hw : W ∈ 𝓝 1) :
    ∀ᶠ x in 𝓝 (chart X), P ∈ flags hp N (chart.symm x) →
      ∃ g ∈ W, P.map g.val.toLinearMap = P ∧ groupConj g (chart X) = x := by
  have hr := (hp.induction_nilpotent hN hn.kill hx).1
  let z := RealClasses.ofMatrix hr ht
  have hf := (finite hp hs hk hd hb hN (fun i ↦ (hn i).le) hr ht).1
  obtain ⟨A,_,ha,hpA,O,ho,hO,hi⟩ :=
    inverse_near hr ht hf (flag_self hp hx) (Filter.univ_mem)
  have hn' := flag_near C P (ha.mem_nhds hpA)
  have h' := orbit_lift (z := z) ⟨chart X,chart_mem hr ht⟩ (inter_mem hw hn')
  have hW : window z ∈ 𝓝 (chart X) := isolate hr ht
  filter_upwards [hW,ho.mem_nhds hO,h'] with y hy hY h hP
  have hz := class_of_flag hp hs hk hb hN hn hy ⟨P,hP⟩
  obtain ⟨g,⟨hg,hgA⟩,he⟩ := h hz
  exact ⟨g,hg,flags_small hp hx hP (hi y hY hz) hpA hgA he,he⟩

theorem line_conjugator (r : realRadical C P) {W : Set C.realGroup} (hw : W ∈ 𝓝 1) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ g ∈ W, P.map g.val.toLinearMap = P ∧
      groupConj g (chart X) = chart X + t • r.val := by
  have h : Tendsto (fun t : ℝ ↦ chart X + t • r.val) (𝓝[>] 0) (𝓝 (chart X)) := by
    simpa only [ContinuousWithinAt,zero_smul,add_zero] using
      (show Continuous (fun t : ℝ ↦ chart X + t • r.val) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hg⟩ := (hpos.and
    (h.eventually (parabolic_near hs hk hd hb hN hn hx ht hw))).exists
  exact ⟨t,(show (0 : ℝ) < t from ht').ne',hg (line_flag hp hx r t)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
