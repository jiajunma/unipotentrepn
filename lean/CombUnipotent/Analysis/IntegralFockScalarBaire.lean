import Mathlib.Topology.Baire.LocallyCompactRegular
import CombUnipotent.Analysis.IntegralFockWord

/-! # Automatic continuity from the compact commutator presentation -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] in
theorem point_of_presentation {E : Type*} [TopologicalSpace E] [SigmaCompactSpace E]
    (p : E → G) (hp : Continuous p) (hs : Function.Surjective p)
    (z : G → Circle) (hz : Continuous (z ∘ p)) : ∃ x, ContinuousAt z x := by
  have hu : ⋃ n, p '' (compactCovering E n) = Set.univ := by
    rw [← Set.image_iUnion,iUnion_compactCovering,Set.image_univ,Set.range_eq_univ.mpr hs]
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i ↦ ((isCompact_compactCovering E i).image hp).isClosed) hu
  let B := compactCovering E n
  let f : B → G := p ∘ Subtype.val
  have hf : Continuous f := hp.comp continuous_subtypeVal
  have hm : Set.range f = p '' B := by rw [show f = p ∘ Subtype.val from rfl,Set.range_comp,Subtype.range_val]
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_compactCovering E n)
  have hq : IsQuotientMap (Set.rangeFactorization f) :=
    hf.rangeFactorization.isClosedMap.isQuotientMap hf.rangeFactorization
      Set.rangeFactorization_surjective
  have hc : ContinuousOn z (Set.range f) :=
    continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr
      (hz.comp continuous_subtypeVal))
  rw [hm] at hc
  exact ⟨y,hc.continuousAt (mem_interior_iff_mem_nhds.mp hy)⟩

theorem split_cont {E : Type*} [TopologicalSpace E] [SigmaCompactSpace E]
    (p : E → G) (hp : Continuous p) (hs : Function.Surjective p)
    (z : G → Circle) (hz : Continuous (z ∘ p))
    (c : G → G → Circle) (hc : Continuous (fun p : G × G ↦ c p.1 p.2))
    (hm : ∀ g h, z (g*h) = z g * z h * c g h) : Continuous z := by
  obtain ⟨x,hx⟩ := point_of_presentation p hp hs z hz
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  let b := x*g⁻¹
  have e : z = fun a ↦ z (b*a) / (z b * c b a) := by
    funext a
    rw [hm,mul_comm (z b),mul_assoc,mul_div_cancel_right]
  have hbx : ContinuousAt (fun a ↦ z (b*a)) g := by
    have hc : ContinuousAt z (b*g) := by simpa only [b,inv_mul_cancel_right] using hx
    have hy : Continuous (fun a : G ↦ b*a) := continuous_const.mul continuous_id
    exact hc.comp hy.continuousAt
  have hd : Continuous (fun a ↦ z b * c b a) :=
    continuous_const.mul (hc.comp (show Continuous (fun a : G ↦ (b,a))
      from continuous_const.prodMk continuous_id))
  have hc : ContinuousAt (fun a ↦ z (b*a) / (z b * c b a)) g := hbx.div' hd.continuousAt
  rw [e]
  exact hc

end BMSZ.Analysis.Heisenberg.Canonical.Action
