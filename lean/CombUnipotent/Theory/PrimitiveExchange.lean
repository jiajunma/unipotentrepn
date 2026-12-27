import CombUnipotent.Theory.PrimitiveIntersection

/-! # The annihilator of a full orthogonal representation above the two special orbits -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
open Filter Topology

namespace Annihilator

variable {R E : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    {d : R →ₐ[ℂ] Module.End ℂ E} {I J : TwoSidedIdeal R}
variable {G : Type*} [Group G] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {t : G →* (E →L[ℂ] E)}

/-- Conjugation by g carries the first primitive ideal into the second
on the differentiated action, with the preimages needed on the second. -/
def Moves (t : G →* (E →L[ℂ] E)) (d : R →ₐ[ℂ] Module.End ℂ E)
    (g : G) (I J : TwoSidedIdeal R) : Prop :=
  ∀ r ∈ J, ∃ s ∈ I, ∀ x, d r (t g x) = t g (d s x)

theorem Moves.block {g : G} (h : Moves t d g I J) {x : E}
    (hx : x ∈ block d I) : t g x ∈ block d J := by
  intro r hr
  obtain ⟨s,hs,he⟩ := h r hr
  rw [he,block_mem.mp hx s hs,map_zero]

theorem Moves.kills {g : G} (h : Moves t d g I J) (hi : I ≤ ideal d) :
    J ≤ ideal d := by
  apply block_top.mp
  apply top_unique
  intro x _
  have hw := h.block (show t g⁻¹ x ∈ Annihilator.block d I by rw [block_top.mpr hi]; trivial)
  change (t g * t g⁻¹) x ∈ Annihilator.block d J at hw
  rw [← map_mul,mul_inv_cancel,map_one] at hw
  exact hw

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
theorem lower (hI : IsCoatom I)
    (hk : I ⊓ J ≤ ideal d) (hne : ¬J ≤ ideal d) :
    ideal d ≤ I := by
  by_contra hn
  have hw : I ⊔ ideal d = ⊤ :=
    hI.2 _ (lt_of_le_not_ge le_sup_left (fun h ↦ hn (le_trans le_sup_right h)))
  obtain ⟨p,hp,q,hq,e⟩ := (TwoSidedIdeal.mem_sup (I := I) (J := ideal d) (x := 1)).mp
    (by rw [hw]; trivial)
  apply hne
  intro r hr
  rw [← one_mul r,← e,add_mul]
  exact (ideal d).add_mem (hk (show p*r ∈ I ⊓ J from
    ⟨I.mul_mem_right p r hp,J.mul_mem_left p r hr⟩)) ((ideal d).mul_mem_right q r hq)

theorem neither [Nontrivial E] (hI : IsCoatom I) (hJ : IsCoatom J) (hne : I ≠ J)
    {g : G} (hm : Moves t d g I J) : ¬I ≤ ideal d := by
  intro h
  have hw : I ⊔ J ≤ ideal d := sup_le h (hm.kills h)
  rw [hI.sup_eq_top_of_ne hJ hne] at hw
  exact proper d (top_unique hw)

/-- If an element interchanges two distinct maximal ideals, the
annihilator of any nonzero representation killed by their intersection
is the intersection, even without irreducibility. -/
theorem exchanged [Nontrivial E] (hI : IsCoatom I) (hJ : IsCoatom J) (hne : I ≠ J)
    {g k : G} (h : Moves t d g I J) (h' : Moves t d k J I) :
    I ⊓ J ≤ ideal d ↔ ideal d = I ⊓ J := by
  refine ⟨fun he ↦ le_antisymm (le_inf ?_ ?_) he,fun he ↦ le_of_eq he.symm⟩
  · exact lower hI he (neither hJ hI hne.symm h')
  · exact lower hJ (by rwa [inf_comm]) (neither hI hJ hne h)

end Annihilator

end BMSZ.Theory
