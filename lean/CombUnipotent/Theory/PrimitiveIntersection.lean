import CombUnipotent.Theory.PrimitiveKernel
import CombUnipotent.Theory.PacketDet

/-! # Continuity and irreducibility turn an intersection condition into a union of packets -/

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
  [PolynormableSpace ℂ E] [T2Space E] [BaireSpace E] {t : G →* (E →L[ℂ] E)}

/-- Conjugation preserves this ideal in the differentiated action. -/
def Fixes (t : G →* (E →L[ℂ] E)) (d : R →ₐ[ℂ] Module.End ℂ E) (I : TwoSidedIdeal R) :=
  ∀ g r, r ∈ I → ∃ s ∈ I, ∀ x, d r (t g x) = t g (d s x)

theorem closed (h : Derived t d) (I : TwoSidedIdeal R) : IsClosed (block d I : Set E) := by
  have : SeparatingDual ℂ E := Analysis.SectionTen.Moment.separating
  have e : (block d I : Set E) =
      ⋂ r ∈ I, ⋂ L : E →L[ℂ] ℂ, {x | L (d r x) = 0} := by
    ext x
    simp only [Set.mem_iInter,SetLike.mem_coe,block_mem,Set.mem_ofPred_eq]
    constructor
    · exact fun hx r hr L ↦ (congrArg L (hx r hr)).trans (map_zero _)
    · intro hx r hr
      exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦
        (hx r hr L).trans (map_zero _).symm
  rw [e]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun L ↦
    isClosed_eq (h.weak r L) continuous_const

omit [PolynormableSpace ℂ E] [T2Space E] [BaireSpace E] in
theorem invariant (h : Fixes t d I) (g : G) (x : E) (hx : x ∈ block d I) :
    t g x ∈ block d I := by
  intro r hr
  obtain ⟨s,hs,he⟩ := h g r hr
  rw [he,block_mem.mp hx s hs,map_zero]

/-- A topologically irreducible representation killed by an intersection
of two invariant ideals is killed by one of them. -/
theorem either (h : Derived t d) (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hc : Fixes t d I) (hk : I ⊓ J ≤ ideal d) :
    I ≤ ideal d ∨ J ≤ ideal d := by
  rcases hi (block d I) (closed h I) (invariant hc) with hb|ht
  · exact Or.inr (block_bot hk hb)
  · exact Or.inl (block_top.mp ht)

theorem union [Nontrivial E] (h : Derived t d)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap)) (hc : Fixes t d I)
    (hI : IsCoatom I) (hJ : IsCoatom J) :
    I ⊓ J ≤ ideal d ↔ ideal d = I ∨ ideal d = J := by
  constructor
  · intro hk
    rw [← maximal hI,← maximal hJ]
    exact either h hi hc hk
  · exact fun e ↦ e.elim (fun e ↦ le_trans inf_le_left (le_of_eq e.symm)) (fun e ↦ le_trans inf_le_right (le_of_eq e.symm))

end Annihilator

end BMSZ.Theory
