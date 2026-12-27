import CombUnipotent.Fock.CovariantPlane

/-! # Polarization on a signed copy of the common plane -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate
variable {I J : Type}

abbrev Block := Bool → Plane

def sign : (I ⊕ J) → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- In a positive copy the complex coordinates are x and the conjugate
of y. In a negative copy both choices reverse. -/
def polar (s : I ⊕ J) : (Plane × Plane) ≃ₗ[ℂ] Block where
  toFun v e := match s,e with
    | .inl _, false => (v.1.1,v.2.1)
    | .inl _, true => (v.2.2,v.1.2)
    | .inr _, false => (v.2.1,v.1.1)
    | .inr _, true => (v.1.2,v.2.2)
  invFun w := match s with
    | .inl _ => (((w false).1,(w true).2),((w false).2,(w true).1))
    | .inr _ => (((w false).2,(w true).1),((w false).1,(w true).2))
  left_inv v := by cases s <;> rfl
  right_inv w := by funext e; cases s <;> cases e <;> rfl
  map_add' v w := by funext e; cases s <;> cases e <;> rfl
  map_smul' c v := by funext e; cases s <;> cases e <;> rfl

def det (a b : Plane) : ℂ := a.1 * b.2 - a.2 * b.1

theorem polar_det (s : I ⊕ J) (v w : Plane × Plane) :
    ∑ e, det (polar s v e) (polar s w e) =
      sign s * (pair v.1 w.2 - pair w.1 v.2) := by
  cases s <;> simp [det,polar,sign,pair] <;> ring

/-- The restriction of the complexified alternating form is the
commutator of the p. 91 Heisenberg group, with purely imaginary values. -/
theorem polar_real (s : I ⊕ J) (v w : Plane) :
    ∑ e, det (polar s (v,bar v) e) (polar s (w,bar w) e) =
      sign s * (form v w - conj (form v w)) := by
  rw [polar_det]
  simp [form,pair,bar,mul_comm]

def action : Mat →ₗ[ℂ] Module.End ℂ (Plane × Plane) where
  toFun X :=
    { toFun := fun v ↦ (act X v.1,act (dual X) v.2)
      map_add' := fun v w ↦ Prod.ext (act_add X X v.1 w.1).2 (act_add (dual X) X v.2 w.2).2
      map_smul' := fun c v ↦ Prod.ext (act_smul X c v.1).2 (act_smul (dual X) c v.2).2 }
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact (act_add X Y v.1 v.1).1
    · change act (dual (X+Y)) v.2 = _
      rw [dual_add]
      exact (act_add (dual X) (dual Y) v.2 v.2).1
  map_smul' c X := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact (act_smul X c v.1).1
    · change act (dual (c • X)) v.2 = _
      rw [dual_smul]
      exact (act_smul (dual X) c v.2).1

theorem action_bracket (X Y : Mat) :
    action (X * Y - Y * X) = action X * action Y - action Y * action X := by
  apply LinearMap.ext
  intro v
  change (act _ _,act _ _) = (act _ _ - act _ _,act _ _ - act _ _)
  rw [dual_bracket,act_bracket,act_bracket]
  rfl

def block (s : I ⊕ J) : Mat →ₗ[ℂ] Module.End ℂ Block := (polar s).conj.toLinearMap ∘ₗ action

theorem block_polar (s : I ⊕ J) (X : Mat) (v u : Plane) :
    block s X (polar s (v,u)) = polar s (act X v,act (dual X) u) := by
  change (polar s).conj (action X) (polar s (v,u)) = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem block_real (s : I ⊕ J) {X : Mat} (h : IsReal X) (v : Plane) :
    block s X (polar s (v,bar v)) = polar s (act X v,bar (act X v)) := by
  rw [block_polar,(real_iff X).mp h]

theorem block_bracket (s : I ⊕ J) (X Y : Mat) :
    block s (X * Y - Y * X) = block s X * block s Y - block s Y * block s X := by
  unfold block
  simp only [comp_apply,LinearEquiv.coe_toLinearMap]
  rw [action_bracket,map_sub]
  simp only [Module.End.mul_eq_comp,
    LinearEquiv.conj_comp]

theorem block_symplectic (s : I ⊕ J) (X : Mat) (a b : Block) :
    (∑ e, det (block s X a e) (b e)) + (∑ e, det (a e) (block s X b e)) = 0 := by
  obtain ⟨⟨v,u⟩,rfl⟩ := (polar s).surjective a
  obtain ⟨⟨w,t⟩,rfl⟩ := (polar s).surjective b
  rw [block_polar,block_polar,polar_det,polar_det]
  dsimp only
  rw [← mul_add]
  convert mul_zero (sign s) using 2
  linear_combination dual_pair X v t - dual_pair X w u

end BMSZ.UnitaryFock.Covariant
