import CombUnipotent.Orbit.InertiaRank
import CombUnipotent.Unitary.Projectors

/-! # The rank recurrence for a two-coloured Jordan decomposition -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W}

theorem Sides.fixed (C : Sides V) (b : Bool) {x : V} (hx : x ∈ range (C.p b)) :
    C.p b x = x := by
  obtain ⟨_,rfl⟩ := hx
  exact C.same _ _

theorem Sides.disjoint (C : Sides V) (b : Bool) :
    Disjoint (range (C.p b)) (range (C.p (!b))) := by
  apply Submodule.disjoint_def.mpr
  rintro _ hx ⟨y,rfl⟩
  rw [← C.fixed b hx,show C.p b (C.p (!b) y) = 0 by simpa using C.other (!b) y]

theorem Reverses.disjoint (h : Reverses C T) (i : ℕ) :
    Disjoint (image C T i true) (image C T i false) := by
  rw [h.image_eq,h.image_eq]
  have hd := C.disjoint (move i true)
  rw [← move_flip] at hd
  exact hd.mono inf_le_right inf_le_right

theorem sum_image (C : Sides V) (T : Module.End ℂ V) (i : ℕ) :
    image C T i true ⊔ image C T i false = range (T^i) := by
  apply le_antisymm (sup_le (range_comp_le_range _ _) (range_comp_le_range _ _))
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,
    by rw [comp_apply,comp_apply,← map_add,C.sum]⟩

def ends (C : Sides V) (T : Module.End ℂ V) (i : ℕ) (b : Bool) :=
  ker T ⊓ image C T i b

theorem end_le (h : Reverses C T) (i : ℕ) (b : Bool) :
    ends C T (i+1) (!b) ≤ ends C T i b := by
  unfold ends
  rw [h.image_eq,h.image_eq,move_succ,move_flip,Bool.not_not]
  exact inf_le_inf_left _ (inf_le_inf_right _ (image_pow_le T (Nat.le_succ i)))

variable [FiniteDimensional ℂ V]

theorem Reverses.total (h : Reverses C T) (i : ℕ) :
    (ranks C T i).1 + (ranks C T i).2 = powerRank T i := by
  have he := Hermitian.dim_sup (h.disjoint i)
  rw [sum_image] at he
  exact he.symm

theorem step (C : Sides V) (T : Module.End ℂ V) (i : ℕ) (b : Bool) :
    finrank ℂ (image C T (i+1) b) + finrank ℂ (ends C T i b) =
      finrank ℂ (image C T i b) := by
  have hh : (image C T i b).map T = image C T (i+1) b := by
    rw [image,image,← range_comp,pow_succ',Module.End.mul_eq_comp,comp_assoc]
  rw [← hh]
  exact Parabolic.dim_image _ _

theorem Reverses.column (h : Reverses C T) (i : ℕ) :
    finrank ℂ (ends C T i true) + finrank ℂ (ends C T i false) = Orbit.column T i := by
  have h₁ := step C T i true
  have h₂ := step C T i false
  have hi := h.total i
  have hj := h.total (i+1)
  have hk := rank_step T i
  unfold ranks at hi hj
  dsimp only at hi hj
  omega

end BMSZ.TypeA.Induction.Graded
