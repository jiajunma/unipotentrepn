import CombUnipotent.Howe.RestrictedRegular

/-!
# Contragredient Harish-Chandra action

Invert the curve for the negative compact direction. The matrix
inverse is its bilinear adjoint, so its velocity is the required
positive direction. On the compact-finite dual the differentiated
action is the negative transpose.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [FiniteDimensional ℂ V] (M : HC s X)

theorem inverse_velocity (a : Q.k) : Q.bilAdjoint Q (-a.val) = a.val := by
  symm
  apply Q.bilAdjoint_unique
  intro x y
  rw [LinearMap.neg_apply,LinearMap.BilinForm.neg_left]
  exact (eq_neg_of_add_eq_zero_right ((Q.mem_k.mp a.prop).1 x y)).symm

theorem restricted_curve (a : Q.k) :
    ∃ c : ℂ → G, c 0 = 1 ∧ ContinuousAt (fun z ↦ s.vacuum (c z)) 0 ∧
      (∀ u : Coordinate V, HasDerivAt (fun z ↦ u (s.rep (c z)).toLinearMap) (u a.val) 0) ∧
      ∀ (l : M.restricted) (f : Dual ℂ M.restricted), HasDerivAt
        (fun z ↦ f (M.restrictedK (c z) l))
        (f (M.restrictedD ⟨a.val,(Q.mem_k.mp a.prop).1⟩ l)) 0 := by
  obtain ⟨c,hc,ht,hr,hd⟩ := M.diff (-a)
  refine ⟨fun z ↦ (c z)⁻¹,by simp [hc],?_,?_,?_⟩
  · have hv (g) : s.vacuum g⁻¹ = (s.vacuum g)⁻¹ := by
      apply mul_left_cancel₀ (s.vacuum_ne g)
      rw [mul_inv_cancel₀ (s.vacuum_ne _),← map_mul,mul_inv_cancel,map_one]
    simp_rw [hv]
    exact ht.inv₀ (s.vacuum_ne _)
  · intro u
    have h := hr (u.comp (Q.bilAdjoint Q))
    simp only [LinearMap.comp_apply,Submodule.coe_neg,inverse_velocity] at h
    simp only [inv_rep]
    exact h
  intro l f
  let A : Q.g := ⟨a.val,(Q.mem_k.mp a.prop).1⟩
  obtain ⟨x,hx,he⟩ := M.finite_test l (M.restrictedD A l) f
  change HasDerivAt _ (f (M.restrictedD A l)) _
  rw [he,restrictedD_apply]
  simp_rw [hx,inv_inv]
  have h : HasDerivAt (fun z ↦ l.val (M.K (c z) x)) (l.val (M.D (-A) x)) 0 := hd x l.val
  rwa [map_neg,LinearMap.neg_apply,map_neg] at h

def restrictedDual (hs : ClassicalCover s) : HC s M.restricted where
  K := M.restrictedK
  D := M.restrictedD
  lie := M.restricted_bracket
  cov g a l := Subtype.ext (M.transpose_cov g a l.val)
  reg := M.restricted_regular hs
  diff := M.restricted_curve

theorem dual_compact (hs : ClassicalCover s) (g : G) (l : M.restricted) (x : X) :
    ((M.restrictedDual hs).K g l).val x = l.val (M.K g⁻¹ x) := rfl

theorem dual_lie (hs : ClassicalCover s) (A : Q.g) (l : M.restricted) (x : X) :
    ((M.restrictedDual hs).D A l).val x = -l.val (M.D A x) := rfl

end BMSZ.AC.HC
