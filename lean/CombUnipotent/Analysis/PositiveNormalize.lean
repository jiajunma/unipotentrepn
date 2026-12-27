import CombUnipotent.Analysis.PositiveGrades
import CombUnipotent.Analysis.CartanConjugacyKAK

/-! # Polar normalization of a classical-space isomorphism -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Classification
open Module ClassicalSpace OrthogonalSum
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
open Polar.Conjugacy

variable (hε : C.ε = D.ε) (hd : C.d = D.d)

def direct : ClassicalSpace (V × W) :=
  signedSum C D.opposite hε.symm hd.symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem direct_h (x y : V × W) :
    (direct C D hε hd).h x y = C.h x.1 y.1 + D.h x.2 y.2 := by
  exact (signedSum_h C D.opposite hε.symm hd.symm x y).trans
    (congrArg (C.h x.1 y.1 + ·) (D.opposite_h x.2 y.2))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem direct_L (x : V × W) : (direct C D hε hd).L x = (C.L x.1,D.L x.2) :=
  Prod.ext rfl (neg_neg _)

include hε hd in
theorem polar {f : V ≃ₗ[ℂ] W} (hJ : ∀ x, f (C.J x) = D.J (f x))
    (hL : ∀ x, f (C.L x) = D.L (f x)) :
    ∃ e : V ≃ₗ[ℂ] W, (∀ x, e (C.J x) = D.J (e x)) ∧
      (∀ x, e (C.L x) = D.L (e x)) ∧ ∀ x y, D.h (e x) (e y) = C.h x y := by
  let A := direct C D hε hd
  let P : End ℂ (V × W) := (LinearMap.inl ℂ V W).comp (LinearMap.fst ℂ V W)
  let Q : End ℂ (V × W) := (LinearMap.inr ℂ V W).comp (LinearMap.snd ℂ V W)
  have hP : Polar.Conjugacy.Symmetric A P := by
    intro x y
    change A.h (x.1,0) y = A.h x (y.1,0)
    rw [direct_h,direct_h]
    simp [ClassicalSpace.h]
  have hQ : Polar.Conjugacy.Symmetric A Q := by
    intro x y
    change A.h (0,x.2) y = A.h x (0,y.2)
    rw [direct_h,direct_h]
    simp [ClassicalSpace.h]
  let p : End ℂ (V × W) := ((LinearEquiv.prodComm ℂ V W).trans
    (f.symm.prodCongr f)).toLinearMap
  have hp : Compatible (1 : A.realGroup) 1 p := by
    constructor
    · exact fun _ ↦ rfl
    · intro x
      refine Prod.ext (f.injective ?_) (hJ x.1)
      change f (f.symm (D.J x.2)) = f (C.J (f.symm x.2))
      rw [hJ,f.apply_symm_apply,f.apply_symm_apply]
    · intro x
      rw [direct_L,direct_L]
      refine Prod.ext (f.injective ?_) (hL x.1)
      change f (f.symm (D.L x.2)) = f (C.L (f.symm x.2))
      rw [hL,f.apply_symm_apply,f.apply_symm_apply]
  have hi : Function.Injective p := ((LinearEquiv.prodComm ℂ V W).trans
    (f.symm.prodCongr f)).injective
  have he (x : V × W) : p (P x) = Q (p x) :=
    Prod.ext (map_zero f.symm) rfl
  have hgram (x : V × W) : gram A p (P x) = P (gram A p x) := by
    change adj A p (p (P x)) = P (adj A p (p x))
    rw [he,adj_intertwines A hP hQ he]
  obtain ⟨D₀⟩ := Polar.Conjugacy.spectrum A hi
  let u := p.comp D₀.normalize
  have hu : Compatible (1 : A.realGroup) 1 u := normalized hp (by simp) (by simp) D₀
  let e := (LinearMap.snd ℂ V W).comp (u.comp (LinearMap.inl ℂ V W))
  have hsplit (x : V) : u (x,0) = (0,e x) := by
    change p (D₀.normalize (P (x,0))) = Q (p (D₀.normalize (x,0)))
    rw [D₀.commute P hgram,he]
  have hi' : Function.Injective u := by
    intro x y h
    apply h_ext A
    intro z
    rw [← D₀.isometry x z,← D₀.isometry y z]
    exact congrArg (fun w ↦ A.h w (u z)) h
  have hi'' : Function.Injective e := by
    intro x y h
    exact congrArg Prod.fst (hi' (show u (x,0) = u (y,0) by rw [hsplit,hsplit,h]))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq e hi'' f.finrank_eq,fun x ↦ ?_,fun x ↦ ?_,fun x y ↦ ?_⟩
  · have h := hu.real (x,0)
    change u (C.J x,D.J 0) = A.J (u (x,0)) at h
    rw [map_zero,hsplit,hsplit] at h
    exact congrArg Prod.snd h
  · have h := hu.grade (x,0)
    change u (A.L (x,0)) = A.L (u (x,0)) at h
    rw [direct_L,map_zero,hsplit,hsplit,direct_L] at h
    exact congrArg Prod.snd h
  · have h : A.h (u (x,0)) (u (y,0)) = A.h (x,0) (y,0) := D₀.isometry _ _
    rw [hsplit,hsplit,direct_h,direct_h] at h
    simpa only [ClassicalSpace.h,map_zero,LinearMap.zero_apply,zero_add,add_zero] using! h

end BMSZ.Analysis.Symplectic.Classification
