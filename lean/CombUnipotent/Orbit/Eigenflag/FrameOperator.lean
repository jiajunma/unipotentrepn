import CombUnipotent.Orbit.Eigenflag.PlaneLine

/-! # Projecting onto a normalized frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

/-- The projection determined by an ordered frame and its row
tests. It is idempotent when the frame is normalized. -/
def frame_operator (L : Fin k → Dual ℂ V) (w : Fin k → V) : Module.End ℂ V :=
  ∑ j, (L j).smulRight (w j)

theorem frame_operator_apply (L : Fin k → Dual ℂ V) (w : Fin k → V) (x : V) :
    frame_operator L w x = ∑ j, L j x • w j := by
  rw [frame_operator,LinearMap.sum_apply]
  rfl

theorem frame_operator_mem (L : Fin k → Dual ℂ V) (w : Fin k → V) (x : V) :
    frame_operator L w x ∈ Submodule.span ℂ (Set.range w) := by
  rw [frame_operator_apply]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem frame_operator_fixed {w : Fin k → V}
    (ht : ∀ i j, L i (w j) = if i = j then 1 else 0) {x : V}
    (hx : x ∈ Submodule.span ℂ (Set.range w)) : frame_operator L w x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    rw [frame_operator_apply]
    simp only [ht,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
      ite_eq_left]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,hx]

end BMSZ.Orbit.Eigenflag
