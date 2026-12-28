import CombUnipotent.Theory.WavefrontTangentLimit
import CombUnipotent.Theory.WavefrontTangentNear

/-! # Surjectivity onto the vertical directions at top real points -/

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

theorem parabolic_tangent : realRadical C P ≤ parabolicImage C P X := by
  intro z hz
  let r : realRadical C P := ⟨z,hz⟩
  let S := parabolicImage C P X
  suffices tangentProbe r 1 ∈ S by
    rw [tangentProbe_one] at this
    exact (Submodule.smul_mem_iff S (show (2 : ℝ) ≠ 0 by norm_num)).mp this
  by_contra h
  have ho := S.isClosed_of_finiteDimensional.isOpen_compl
  have hw := (ho.preimage (tangentProbe_continuous r)).mem_nhds (x := 1) h
  obtain ⟨t,ht',g,hg,hP,he⟩ := line_conjugator hs hk hd hb hN hn hx ht r hw
  exact hg (tangentProbe_mem r hP ht' he)

theorem radical_commutator (R : Module.End ℂ V) (hR : R ∈ Levi.strict C P)
    (hr : C.IsReal R) :
    ∃ Z : Module.End ℂ V, RealElement C Z ∧ (∀ v ∈ P, Z v ∈ P) ∧ Z * X - X * Z = R := by
  have hv : chart R ∈ realRadical C P := by
    change chart.symm (chart R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart R))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨hR,hr⟩
  obtain ⟨z,hz,he⟩ := parabolic_tangent hs hk hd hb hN hn hx ht hv
  exact ⟨chart.symm z,hz.1,hz.2,chart.injective he⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
