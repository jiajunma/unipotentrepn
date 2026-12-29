import CombUnipotent.Howe.SheetVelocity
import CombUnipotent.Howe.RestrictedDual

/-!
# Compact infinitesimal relations from the group relations

The two modules may specify different lifts of the compact tangent.
Only first derivatives of the matrix entries and continuity of the
vacuum scalar at zero are needed to compare the lifts.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}
  [FiniteDimensional ℂ V]
open OrbitFibre

variable (M : HC s X) (N : HC s Y)

omit [FiniteDimensional ℂ V] in
theorem velocity_along (hs : ClassicalCover s) (a : Q.k) (c : ℂ → G)
    (hc : c 0 = 1) (hv : ContinuousAt (fun z ↦ s.vacuum (c z)) 0)
    (hm : ∀ u : Coordinate V,
      HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u a.val) 0)
    (x : X) (L : Dual ℂ X) :
    HasDerivAt (fun t : ℝ ↦ L (M.K (c t) x)) (L (M.D ⟨a.val,(Q.mem_k.mp a.prop).1⟩ x)) 0 := by
  obtain ⟨b,hb,hw,hn,hd⟩ := M.diff a
  have he (f : ℂ → G) (h : f 0 = 1) : f ((0:ℝ):ℂ) = 1 := by
    rw [Complex.ofReal_zero,h]
  have ht (f : ℂ → G) (h : ContinuousAt (fun z ↦ s.vacuum (f z)) 0) :
      ContinuousAt (fun t : ℝ ↦ s.vacuum (f t)) 0 := by
    have h' : ContinuousAt (fun z ↦ s.vacuum (f z)) ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero]
    exact h'.comp Complex.continuous_ofReal.continuousAt
  have ha (u : Coordinate V) : SameVelocity (fun t ↦ u (s.rep (b t)).toLinearMap)
      (fun t ↦ u (s.rep (c t)).toLinearMap) := by
    refine ⟨by simp only [he b hb,he c hc],u a.val,?_,?_⟩
    · exact HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (b z)).toLinearMap)
        (by simpa only [Complex.ofReal_zero] using hn u)
    exact HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (c z)).toLinearMap)
      (by simpa only [Complex.ofReal_zero] using hm u)
  obtain ⟨_,r,h₁,h₂⟩ := (M.reg.coefficient x L).same_velocity hs
    (c := fun t ↦ b t) (d := fun t ↦ c t) (he b hb) (he c hc) (ht b hw) (ht c hv) ha
  have h₃ : HasDerivAt (fun t : ℝ ↦ L (M.K (b t) x))
      (L (M.D ⟨a.val,(Q.mem_k.mp a.prop).1⟩ x)) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ L (M.K (b z) x))
      (by simpa only [Complex.ofReal_zero] using hd x L)
  exact (h₁.unique h₃) ▸ h₂

theorem compact_balance (hs : ClassicalCover s) (f : X →ₗ[ℂ] Y →ₗ[ℂ] U)
    (hk : ∀ g x y, f (M.K g x) (N.K g y) = f x y) (a : Q.k) (x : X) (y : Y) :
    let A : Q.g := ⟨a.val,(Q.mem_k.mp a.prop).1⟩
    f (M.D A x) y + f x (N.D A y) = 0 := by
  let A : Q.g := ⟨a.val,(Q.mem_k.mp a.prop).1⟩
  obtain ⟨c,hc,ht,hr,hd⟩ := M.diff (-a)
  have hv : ContinuousAt (fun z ↦ s.vacuum (c z)⁻¹) 0 := by
    have h (g) : s.vacuum g⁻¹ = (s.vacuum g)⁻¹ := by
      apply mul_left_cancel₀ (s.vacuum_ne g)
      rw [mul_inv_cancel₀ (s.vacuum_ne _),← map_mul,mul_inv_cancel,map_one]
    simp_rw [h]
    exact ht.inv₀ (s.vacuum_ne _)
  have hm (u : Coordinate V) : HasDerivAt
      (fun z ↦ u (s.rep (c z)⁻¹).toLinearMap) (u a.val) 0 := by
    have h := hr (u.comp (Q.bilAdjoint Q))
    simp only [LinearMap.comp_apply,Submodule.coe_neg,inverse_velocity] at h
    simp only [inv_rep]
    exact h
  have he (g : G) : f (M.K g x) y = f x (N.K g⁻¹ y) := by
    have h := hk g x (N.K g⁻¹ y)
    have hh : N.K g (N.K g⁻¹ y) = y := by
      change (N.K g * N.K g⁻¹) y = y
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rwa [hh] at h
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have h₁ : HasDerivAt (fun t : ℝ ↦ l (f (M.K (c t) x) y)) (l (f (M.D (-A) x) y)) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ l (f (M.K (c z) x) y))
      (by rw [Complex.ofReal_zero]; exact hd x (l.comp (f.flip y)))
  have h₂ : HasDerivAt (fun t : ℝ ↦ l (f x (N.K (c t)⁻¹ y))) (l (f x (N.D A y))) 0 :=
    N.velocity_along hs a (fun z ↦ (c z)⁻¹) (by rw [hc,inv_one]) hv hm y (l.comp (f x))
  simp_rw [he] at h₁
  have h := h₁.unique h₂
  rw [map_neg,LinearMap.neg_apply,map_neg,LinearMap.neg_apply,map_neg] at h
  change l (f (M.D A x) y + f x (N.D A y)) = 0
  rw [map_add,← h,add_neg_cancel]

end BMSZ.AC.HC
