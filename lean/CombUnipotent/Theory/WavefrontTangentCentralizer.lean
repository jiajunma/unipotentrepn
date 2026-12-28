import CombUnipotent.Theory.WavefrontTangentTrace
import CombUnipotent.Theory.WavefrontTangentRadical

/-! # Top real centralizers stabilize the inducing flag infinitesimally -/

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

theorem centralizer_stabilizes {z : Chart V} (hz : z ∈ realLie C)
    (he : orbitDifferential X z = 0) : z ∈ parabolicLie C P := by
  rw [parabolic_split hp]
  exact annihilator_split hp hz (fun _ hr ↦
    centralizer_orthogonal X he (parabolic_tangent hs hk hd hb hN hn hx ht hr))

theorem parabolic_kernel :
    ker (orbitDifferential X) ⊓ realLie C =
      ker (orbitDifferential X) ⊓ parabolicLie C P := by
  apply le_antisymm
  · exact fun _ hz ↦ ⟨hz.1,centralizer_stabilizes hs hk hd hb hN hn hx ht hz.2 hz.1⟩
  · exact fun _ hz ↦ ⟨hz.1,hz.2.1⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
