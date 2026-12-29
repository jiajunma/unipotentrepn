import CombUnipotent.Orbit.IntertwiningAutomorphism
import CombUnipotent.Orbit.ParabolicAction

/-!
# Leading blocks modulo the corner

The action on the quotient of the fibre by corner translations is
controlled by the restriction of A to the kernel of the nilpotent.
We retain both real structures in the diagonal and shear operations.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {L : Submodule ℂ V}

namespace WittData
variable (Z : WittData C D H)

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem real_assemble (hn : RealElement C N) (ha : Intertwines C.J Z.left A)
    (ht : Intertwines Z.right Z.left T)
    (hc : ∀ w z, D (T w) z + C.ε * D (T z) w = 0) :
    RealElement H (assemble C D N A T).block := by
  constructor
  · intro x y
    rw [Z.form,Z.form]
    exact (Z.compatible (A := A) hn.skew hc).skew x y
  · intro x
    simp only [Z.action,assemble,block_apply,map_add,map_zero]
    rw [ha,ht,hn.real,Z.off_real ha]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem real_leading (hn : RealElement C N) (ha : Intertwines C.J Z.left A) :
    RealElement H (assemble C D N A 0).block :=
  Z.real_assemble hn ha (by intro; simp) (by simp)

omit [FiniteDimensional ℂ V] in
theorem lift_first (hs : RowType C s 0) (f : U ≃ₗ[ℂ] U)
    (hf : Intertwines Z.left Z.left f.toLinearMap) :
    ∃ k : W ≃ₗ[ℂ] W, Intertwines Z.right Z.right k.toLinearMap ∧ ∀ u w, D (f u) (k w) = D u w := by
  have hi : Function.Injective D.flip := ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦
    Z.dual _ (fun u ↦ LinearMap.congr_fun (mem_ker.mp hw) u)
  have hd : finrank ℂ W = finrank ℂ (Dual ℂ U) := by rw [Subspace.dual_finrank_eq,Z.dim]
  let e := LinearEquiv.ofBijective D.flip
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let k := (e.trans f.symm.dualMap).trans e.symm
  have hk (u w) : D (f u) (k w) = D u w := by
    change e (e.symm (f.symm.dualMap (e w))) (f u) = _
    rw [e.apply_symm_apply]
    change e w (f.symm (f u)) = _
    rw [f.symm_apply_apply]
    rfl
  refine ⟨k,?_,hk⟩
  intro w
  apply sub_eq_zero.mp
  apply Z.dual
  intro u
  obtain ⟨v,rfl⟩ := f.surjective u
  obtain ⟨x,rfl⟩ := (Z.left_sq hs).surjective v
  have hf' : Z.left (f x) = f (Z.left x) := hf x
  change D (f (Z.left x)) (Z.right (k w) - k (Z.right w)) = 0
  rw [map_sub,hk,← hf',Z.pairing,Z.pairing,hk,sub_self]

/-- Equality on the old kernel admits an arbitrary equivariant shear. -/
theorem over_of_agree (hs : RowType C s 0) (hn : RealElement C N)
    (ha : Intertwines C.J Z.left A) (hb : Intertwines C.J Z.left A')
    (he : ∀ v ∈ ker N, A v = A' v) (T : W →ₗ[ℂ] U) :
    ∃ T', Over H (assemble C D N A T).block (assemble C D N A' T').block := by
  have h : Intertwines C.J Z.left (A' - A) := by
    intro x
    rw [LinearMap.sub_apply,map_sub,hb,ha,LinearMap.sub_apply]
  obtain ⟨B,hB,hf⟩ := (show Intertwines C.J C.J N from hn.real).factor h
    (JSquare.of_classical hs.square) (Z.left_sq hs)
    (fun x hx ↦ mem_ker.mpr (by rw [LinearMap.sub_apply,he x hx,sub_self]))
  exact ⟨_,Z.shear_over hn.skew hB (fun v ↦ by rw [hf,LinearMap.sub_apply,add_sub_cancel]) T⟩

/-- A diagonal change on the middle and first spaces followed by a shear. -/
theorem move_leading (hs : RowType C s 0) (hn : RealElement C N)
    (ha : Intertwines C.J Z.left A) (hb : Intertwines C.J Z.left A')
    {g : V ≃ₗ[ℂ] V} (hg : Conjugate C C N N g)
    (hm : (ker N ⊓ ker A).map g.toLinearMap = ker N ⊓ ker A') (T : W →ₗ[ℂ] U) :
    ∃ T', Over H (assemble C D N A T).block (assemble C D N A' T').block := by
  let B := A ∘ₗ g.symm.toLinearMap
  have hB : Intertwines C.J Z.left B :=
    ha.comp (show Intertwines C.J C.J g.symm.toLinearMap from hg.symm.real)
  have heq : ker N ⊓ ker B = ker N ⊓ ker A' := by
    rw [← hm]
    ext v
    constructor
    · intro hv
      exact ⟨g.symm v,⟨mem_ker.mpr (by rw [hg.symm.act,mem_ker.mp hv.1,map_zero]),hv.2⟩,
        g.apply_symm_apply v⟩
    · rintro ⟨w,hw,rfl⟩
      constructor
      · change N (g w) = 0
        rw [hg.act,mem_ker.mp hw.1,map_zero]
      · change A (g.symm (g w)) = 0
        rw [g.symm_apply_apply,mem_ker.mp hw.2]
  obtain ⟨f,hf,he⟩ := Intertwines.automorphism_on
    (show Hermitian.Stable C.J (ker N) by simpa using hn.stable_ker 1) hB hb
    (Z.left_sq hs) heq
  obtain ⟨k,hk,hp⟩ := Z.lift_first hs f hf
  let R := f.toLinearMap ∘ₗ B
  let T₀ := f.toLinearMap ∘ₗ T ∘ₗ k.symm.toLinearMap
  have h₀ : Over H (assemble C D N A T).block (assemble C D N R T₀).block := by
    refine Z.diagonal_over hf hg hk hp (fun v ↦ ?_) (fun w ↦ ?_)
    · change f (A (g.symm (g v))) = _
      rw [g.symm_apply_apply]
    · change f (T (k.symm (k w))) = _
      rw [k.symm_apply_apply]
  obtain ⟨T',ht⟩ := Z.over_of_agree hs hn (hf.comp hB) hb he T₀
  exact ⟨T',h₀.trans ht⟩

end WittData
end BMSZ.Orbit.Parabolic
