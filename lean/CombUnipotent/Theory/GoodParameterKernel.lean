import CombUnipotent.Theory.GoodParameterRealized

/-! # A square-zero central operator on a topologically irreducible module -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen Annihilator

variable {R E G : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  [T2Space E] [BaireSpace E] [Group G]
  {t : G →* (E →L[ℂ] E)} {d : R →ₐ[ℂ] Module.End ℂ E}

/-- Weak continuity suffices for closedness of the kernel of an
enveloping-algebra operator. -/
theorem closed_kernel (h : Derived t d) (u : R) :
    IsClosed (LinearMap.ker (d u) : Set E) := by
  have : SeparatingDual ℂ E := Moment.separating
  have e : (LinearMap.ker (d u) : Set E) = ⋂ L : E →L[ℂ] ℂ, {x | L (d u x) = 0} := by
    ext x
    simp only [Set.mem_iInter,SetLike.mem_coe,LinearMap.mem_ker,Set.mem_ofPred_eq]
    constructor
    · intro hx L
      rw [hx,map_zero]
    intro hx
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦
      (hx L).trans (map_zero _).symm
  rw [e]
  exact isClosed_iInter fun L ↦ isClosed_eq (h.weak u L) continuous_const

/-- A relative invariant in the enveloping algebra, of square zero
on the module, kills all of it. This applies to the Pfaffian on a
disconnected even orthogonal group. -/
theorem square_zero (h : Derived t d)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (u : R) (hz : u * u ∈ ideal d)
    (ha : ∀ g x, d u x = 0 → d u (t g x) = 0) : u ∈ ideal d := by
  apply mem.mpr
  rcases hi (LinearMap.ker (d u)) (closed_kernel h u) ha with e|e
  · intro x
    have hx := mem.mp hz x
    rw [map_mul] at hx
    exact (Submodule.eq_bot_iff _).mp e (d u x) hx
  · intro x
    exact Submodule.eq_top_iff'.mp e x

end BMSZ.Theory.GoodParameter
