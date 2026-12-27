import CombUnipotent.Fock.CovariantWeyl

/-! # The symplectic Lie algebra of the signed direct sum -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type} [Fintype I] [Fintype J]

theorem omega_skew (v w : Space I J) : omega v w = -omega w v := by
  simp only [omega,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold det; ring

theorem omega_add (v w u : Space I J) : omega (v + w) u = omega v u + omega w u := by
  simp only [omega,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [det]; ring

theorem omega_smul (c : ℂ) (v w : Space I J) : omega (c • v) w = c * omega v w := by
  simp only [omega,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [det]; ring

theorem omega_sub (v w u : Space I J) : omega (v - w) u = omega v u - omega w u := by
  simp only [omega,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [det]; ring

/-- Infinitesimally symplectic endomorphisms, written using skewness of Ω. -/
def sp (I J : Type) [Fintype I] [Fintype J] : Submodule ℂ (Module.End ℂ (Space I J)) where
  carrier := {X | ∀ v w, omega (X v) w = omega (X w) v}
  add_mem' := by
    intro X Y hX hY v w
    rw [LinearMap.add_apply,LinearMap.add_apply,omega_add,omega_add,hX v w,hY v w]
  zero_mem' := by
    intro v w
    simp [omega,det]
  smul_mem' := by
    intro c X hX v w
    rw [LinearMap.smul_apply,LinearMap.smul_apply,omega_smul,omega_smul,hX v w]

theorem sp_iff (X : Module.End ℂ (Space I J)) :
    X ∈ sp I J ↔ ∀ v w, omega (X v) w = omega (X w) v := Iff.rfl

theorem sp_bracket {X Y : Module.End ℂ (Space I J)} (hX : X ∈ sp I J) (hY : Y ∈ sp I J) :
    X * Y - Y * X ∈ sp I J := by
  rw [sp_iff] at *
  intro v w
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,omega_sub]
  rw [hX (Y v) w,hY (X v) w,omega_skew (X w) (Y v),omega_skew (Y w) (X v),
    hX (Y w) v,hY (X w) v]
  abel

/-- The ordinary tensor action of the complexified common Lie algebra. -/
def standard : Mat →ₗ[ℂ] Module.End ℂ (Space I J) where
  toFun X :=
    { toFun := fun v i ↦ block i.1 X (fun e ↦ v (i.1,e)) i.2
      map_add' := by
        intro v w
        funext i
        exact congrFun ((block i.1 X).map_add (fun e ↦ v (i.1,e)) (fun e ↦ w (i.1,e))) i.2
      map_smul' := by
        intro c v
        funext i
        exact congrFun ((block i.1 X).map_smul c (fun e ↦ v (i.1,e))) i.2 }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro v
    funext i
    simp
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro v
    funext i
    simp

omit [Fintype I] [Fintype J] in
theorem standard_apply (X : Mat) (v : Space I J) (s : I ⊕ J) (e : Bool) :
    standard X v (s,e) = block s X (fun t ↦ v (s,t)) e := rfl

omit [Fintype I] [Fintype J] in
theorem standard_bracket (X Y : Mat) :
    standard (I := I) (J := J) (X * Y - Y * X) =
      standard X * standard Y - standard Y * standard X := by
  apply LinearMap.ext
  intro v
  funext ⟨s,e⟩
  rw [standard_apply,block_bracket]
  rfl

theorem standard_sp (X : Mat) : standard X ∈ sp I J := by
  rw [sp_iff]
  intro v w
  rw [omega_skew (standard X w),← add_eq_zero_iff_eq_neg]
  simp only [omega,Fintype.sum_prod_type,standard_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun s _ ↦ block_symplectic s X (fun e ↦ v (s,e)) (fun e ↦ w (s,e))


/-- The real underlying space, with one copy for each vector of a
signature basis of the other tensor factor. -/
def embed (v : (I ⊕ J) → Plane) : Space I J :=
  fun i ↦ polar i.1 (v i.1,bar (v i.1)) i.2

omit [Fintype I] [Fintype J] in
theorem standard_real {X : Mat} (h : IsReal X) (v : (I ⊕ J) → Plane) :
    standard X (embed v) = embed (fun s ↦ act X (v s)) := by
  funext ⟨s,e⟩
  exact congrFun (block_real s h (v s)) e

open scoped ComplexConjugate in
theorem omega_embed (v w : (I ⊕ J) → Plane) :
    omega (embed v) (embed w) = ∑ s, sign s * (form (v s) (w s) - conj (form (v s) (w s))) := by
  rw [omega,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ ↦ polar_real s (v s) (w s)

omit [Fintype I] [Fintype J] in
theorem split_plane (z : Plane × Plane) : ∃ a b : Plane,
    z = (a,bar a) + Complex.I • (b,bar b) := by
  refine ⟨(1/2 : ℂ) • (z.1 + bar z.2),(-Complex.I / 2) • (z.1 - bar z.2),?_⟩
  have hc : (starRingEnd ℂ) 2 = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  ext <;> simp [bar,hc] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

omit [Fintype I] [Fintype J] in
theorem split_real (v : Space I J) : ∃ a b, v = embed a + Complex.I • embed b := by
  choose a b h using fun s : I ⊕ J ↦ split_plane ((polar s).symm (fun e ↦ v (s,e)))
  refine ⟨a,b,?_⟩
  funext ⟨s,e⟩
  have eq := congrArg (polar s) (h s)
  rw [LinearEquiv.apply_symm_apply,map_add,map_smul] at eq
  exact congrFun eq e

end BMSZ.UnitaryFock.Covariant
