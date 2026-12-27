import CombUnipotent.Unitary.GradedMultiplicity

/-! # Match pairs of graded Jordan heads and retain the two projections -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

variable {H : Bool → Submodule ℂ V} {K : Bool → Submodule ℂ W}

def join (p : ∀ b, Part C T n b (H b)) :
    (H true × H false) ≃ₗ[ℂ] ↥(H true ⊔ H false) := by
  let a : H true × H false →ₗ[ℂ] ↥(H true ⊔ H false) :=
    (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  apply LinearEquiv.ofBijective a
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩ he
    have h : x.val + y.val = z.val + w.val := congrArg Subtype.val he
    have hl := congrArg (C.p true) h
    have hr := congrArg (C.p false) h
    rw [map_add,map_add,((p true).grade x.prop).1,((p true).grade z.prop).1,
      show C.p true y.val = 0 from ((p false).grade y.prop).2,
      show C.p true w.val = 0 from ((p false).grade w.prop).2,add_zero,add_zero] at hl
    rw [map_add,map_add,((p false).grade y.prop).1,((p false).grade w.prop).1,
      show C.p false x.val = 0 from ((p true).grade x.prop).2,
      show C.p false z.val = 0 from ((p true).grade z.prop).2,zero_add,zero_add] at hr
    exact Prod.ext (Subtype.ext hl) (Subtype.ext hr)
  · intro x
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp x.prop
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext he⟩

theorem join_grade (p : ∀ b, Part C T n b (H b)) (b : Bool) (x : H true × H false) :
    C.p b (join p x) = join p (if b then (x.1,0) else (0,x.2)) := by
  change C.p b (x.1.val + x.2.val) = _
  cases b
  · change _ = (0 : V) + x.2.val
    rw [map_add,show C.p false x.1.val = 0 from ((p true).grade x.1.prop).2,
      ((p false).grade x.2.prop).1]
  · change _ = x.1.val + (0 : V)
    rw [map_add,((p true).grade x.1.prop).1,
      show C.p true x.2.val = 0 from ((p false).grade x.2.prop).2]

def matchPair (p : ∀ b, Part C T n b (H b)) (q : ∀ b, Part D N n b (K b))
    (e : ∀ b, H b ≃ₗ[ℂ] K b) :
    ↥(H true ⊔ H false) ≃ₗ[ℂ] ↥(K true ⊔ K false) :=
  (join p).symm.trans (((e true).prodCongr (e false)).trans (join q))

theorem matchPair_grade (p : ∀ b, Part C T n b (H b)) (q : ∀ b, Part D N n b (K b))
    (e : ∀ b, H b ≃ₗ[ℂ] K b) (b : Bool) (x : ↥(H true ⊔ H false)) :
    ∃ y, C.p b x = y.val ∧ D.p b (matchPair p q e x) = (matchPair p q e y).val := by
  obtain ⟨z,rfl⟩ := (join p).surjective x
  refine ⟨_,join_grade p b z,?_⟩
  rw [matchPair,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,
    join_grade q,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  cases b <;> simp

end BMSZ.TypeA.Induction.Graded
