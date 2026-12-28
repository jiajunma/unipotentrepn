import CombUnipotent.Theory.ParabolicTraceChart

/-! # Compact control of all Levi and radical variables in the trace kernel -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Chart
variable (c : Chart p)
include c

theorem weight : Continuous fun m ↦ (Real.sqrt (p.modulus m) : ℂ) :=
  Complex.continuous_ofReal.comp c.modular.sqrt

variable [IsTopologicalGroup G]

theorem support {S : Set G} (hs : IsCompact S) :
    ∃ L : Set M, ∃ N : Set p.N, IsCompact L ∧ IsCompact N ∧
    ∀ (k t : p.K) (l : M) (n : p.N), k.val⁻¹ * p.embed l * n.val * t.val ∈ S →
      l ∈ L ∧ n ∈ N := by
  let _ := c.compact
  let r (z : (p.K × G) × p.K) := z.1.1.val * z.1.2 * z.2.val⁻¹
  have hr : Continuous r := by unfold r; fun_prop
  have h := c.proper.isCompact_preimage
    (((isCompact_univ.prod hs).prod isCompact_univ).image hr)
  refine ⟨_,_,h.image continuous_fst,h.image continuous_snd,?_⟩
  intro k t l n hz
  suffices (l,n) ∈ (fun z : M × p.N ↦ p.embed z.1 * z.2.val) ⁻¹'
      (r '' ((Set.univ ×ˢ S) ×ˢ Set.univ)) from
    ⟨⟨_,this,rfl⟩,⟨_,this,rfl⟩⟩
  refine ⟨((k,_),t),⟨⟨Set.mem_univ _,hz⟩,Set.mem_univ _⟩,?_⟩
  dsimp only [r]
  group

end Chart

end BMSZ.Theory.CharacterSpace.Parabolic
