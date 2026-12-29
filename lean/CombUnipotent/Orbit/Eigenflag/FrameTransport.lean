import CombUnipotent.Orbit.Eigenflag.RegularBrackets

/-! # Transporting a plane between two normalized frames -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

/-- This operator is the identity at the initial point and sends
the initial normalized columns to the moving normalized columns. -/
def frame_transport (L : Fin k → Dual ℂ V) (w v : Fin k → V) : Module.End ℂ V :=
  1 - frame_operator L w + frame_operator L v

theorem frame_transport_self (L : Fin k → Dual ℂ V) (w : Fin k → V) :
    frame_transport L w w = 1 := sub_add_cancel _ _

theorem frame_transport_apply {w : Fin k → V}
    (ht : ∀ i j, L i (w j) = if i = j then 1 else 0) (v : Fin k → V) (j : Fin k) :
    frame_transport L w v (w j) = v j := by
  change w j - frame_operator L w (w j) + frame_operator L v (w j) = v j
  rw [frame_operator_fixed ht (Submodule.subset_span (Set.mem_range_self j)),sub_self,
    zero_add,frame_operator_apply]
  simp only [ht,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left]

theorem frame_transport_map {w : Fin k → V}
    (ht : ∀ i j, L i (w j) = if i = j then 1 else 0) (v : Fin k → V) :
    (Submodule.span ℂ (Set.range w)).map (frame_transport L w v) =
      Submodule.span ℂ (Set.range v) := by
  rw [Submodule.map_span,← Set.range_comp]
  exact congrArg (fun f : Fin k → V ↦ Submodule.span ℂ (Set.range f)) (funext (frame_transport_apply ht v))

end BMSZ.Orbit.Eigenflag
