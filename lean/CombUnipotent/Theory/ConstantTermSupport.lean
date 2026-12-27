import CombUnipotent.Theory.ConstantTermTransitivity

/-! # Compact support and absolute convergence of the actual triple integral -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory
namespace CharacterSpace.Parabolic

attribute [local instance] measK measN

variable {G M H : Type} [Group G] [Group M] [Group H]
    {p : Parabolic M G} {q : Parabolic H M} {d : Parabolic H G}
variable [TopologicalSpace G] [IsTopologicalGroup G]

def integrand (d : Parabolic H G) (f : G → ℂ) (h : H) (x : d.K × d.N) : ℂ :=
  f (x.1.val⁻¹ * d.embed h * x.2.val * x.1.val)

theorem supported [CompactSpace d.K] (closed : IsClosed (d.N : Set G))
    {f : G → ℂ} (hf : HasCompactSupport f) (h : H) :
    HasCompactSupport (d.integrand f h) := by
  let r : d.K × G → G := fun x ↦ (d.embed h)⁻¹ * x.1.val * x.2 * x.1.val⁻¹
  have hr : Continuous r := by unfold r; fun_prop
  have hb := closed.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_univ.prod (show IsCompact (tsupport f) from hf)).image hr)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hb)
  rintro ⟨k,n⟩ hx
  refine ⟨Set.mem_univ _,⟨(k,k.val⁻¹ * d.embed h * n.val * k.val),
    ⟨Set.mem_univ _,subset_tsupport f hx⟩,?_⟩⟩
  simp only [r]
  group

namespace Chain
variable (c : Chain p q d)

include c in
theorem absolute [CompactSpace d.K] [OpensMeasurableSpace (d.K × d.N)]
    [IsFiniteMeasureOnCompacts (d.dk.prod d.dn)]
    (closed : IsClosed (d.N : Set G)) {f : G → ℂ}
    (hc : Continuous f) (hf : HasCompactSupport f) (h : H) :
    Absolute p q f h := by
  let := c.small
  let := c.large
  let := c.finite
  have hi : Continuous (d.integrand f h) := by unfold integrand; fun_prop
  have h₁ := hi.integrable_of_hasCompactSupport (μ := d.dk.prod d.dn) (supported closed hf h)
  have h₂ := (c.compactVol.prod c.radicalVol).integrable_comp_of_integrable h₁
  have he : Function.uncurry (joint p q f h) =
      d.integrand f h ∘ Prod.map c.compact c.radical := by
    funext ⟨k,u,n⟩
    simp only [Function.uncurry_apply_pair,Function.comp_apply,Prod.map_apply,
      integrand,c.same,c.product,c.embedding,joint,map_mul,mul_assoc]
  rwa [Absolute,he]

end Chain
end CharacterSpace.Parabolic

end BMSZ.Theory
