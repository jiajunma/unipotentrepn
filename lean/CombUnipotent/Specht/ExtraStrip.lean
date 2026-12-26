import CombUnipotent.Specht.ExtraAverage

/-! # Horizontal and vertical strips on the negative side of a signed label -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum OAI.Saxl
variable {a b z n : ℕ} {K : Type} [Fintype K] (e : Fin a ⊕ Fin b ≃ K)
  (d : Fin b ⊕ Fin z ≃ Fin n) (col : Bool) (p : Nat.Partition a) (q : Nat.Partition n)
  (g : SignedPerm K)

theorem extra_factor (m : Colors K (Fintype.card (Fin b)))
    (x : SignedPerm (Fin a) × SignedPerm (Fin b))
    (hx : permute (move e m) * block e x = g * permute (move e m))
    (y : SignedPerm (Fin z)) :
    atColor (extra e d) (pairYoung p q) (extendColor d m) (blocks (g,y)) * factor col true y =
      (parity x.2 * (young p).character x.1.π) *
        ((young q).character (permBlock d (x.2.π,y.π)) * ordinary col y.π) := by
  rw [extra_fixed e d _ _ _ _ _ hx,pair_trace,factor_neg]
  calc
    _ = parity y * parity y * ((parity x.2 * (young p).character x.1.π) *
        ((young q).character (permBlock d (x.2.π,y.π)) * ordinary col y.π)) := by ring
    _ = _ := by rw [parity_sq,one_mul]

theorem extra_strip (m : Colors K (Fintype.card (Fin b))) :
    extraMean col g (extra e d) (pairYoung p q) (extendColor d m) =
    ∑ u : Nat.Partition b, (strip col (partitionDiagram u) (partitionDiagram q) : ℂ) *
      atColor e (pairYoung p u) m g := by
  unfold extraMean
  by_cases h : Fixes m.val g.π
  · obtain ⟨x,hx⟩ := fixed_move e m g h
    simp_rw [extra_factor e d col p q g m x hx]
    rw [mean_mul,inflate_mean (fun y ↦ (young q).character (permBlock d (x.2.π,y)) *
      ordinary col y),strip_average,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [at_fixed e _ _ _ _ hx,pair_trace]
    ring
  · simp only [extra_zero e d _ _ _ _ h,at_support e _ _ _ h,zero_mul,mul_zero,
      mean_const,sum_const_zero]

include d in
theorem right_strip (f : Fin a ⊕ Fin n ≃ K ⊕ Fin z) :
    mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col true y) =
    ∑ u : Nat.Partition b, (strip col (partitionDiagram u) (partitionDiagram q) : ℂ) *
      (label e p u).character g := by
  have hf : (label f p q).character = (label (extra e d) p q).character :=
    change_character f (extra e d) (pairYoung p q)
  rw [hf,extra_survive]
  simp_rw [extra_strip]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum,label,bi_character]

end BMSZ.Counting.Wreath
