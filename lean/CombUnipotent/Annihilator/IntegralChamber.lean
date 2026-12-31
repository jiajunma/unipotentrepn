import CombUnipotent.Annihilator.IntegralMirror

/-! # Linear chambers for the integral reflection group -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable (μ : B.Weight)

theorem integral_system (hr : R.RegularWeight μ) (hd : R.DominantWeight μ) :
    ∃ S : WallSystem B.Weight (R.integralRoots μ), S.base = μ ∧
      (∀ a, S.act a = (R.reflect a.val).toEquiv) ∧
      ∀ a x, S.val a x = R.realTest μ a x / R.realTest μ a μ := by
  have ho (a : R.integralRoots μ) : R.realTest μ a μ ≠ 0 := (R.realTest_pos μ hr hd a).ne'
  choose c t ht he hc using R.integral_mirror μ
  let S : WallSystem B.Weight (R.integralRoots μ) := {
    base := μ
    val := fun a x ↦ R.realTest μ a x / R.realTest μ a μ
    act := fun a ↦ (R.reflect a.val).toEquiv
    pull := c
    unit := fun a ↦ div_self (ho a)
    separate := R.realTest_separate μ μ ho
    twice := fun a x ↦ (R.reflect a.val).symm_apply_apply x
    neg := by
      intro a x
      change R.realTest μ a (R.reflect a.val x) / _ = _
      rw [R.test_neg,neg_div]
    change := by
      intro a b x
      obtain ⟨m,hm⟩ := R.test_change μ a b
      simp only [LinearEquiv.coe_toEquiv,hm]
      exact RealWall.normal_change _ _ _ _ _ (ho a) (ho b)
    regular := by
      intro a b
      change R.realTest μ b (R.reflect a.val μ) / _ ≠ _
      rw [he]
      exact div_ne_zero (mul_ne_zero (ht a b) (ho _)) (ho b)
    transport := by
      intro a b x
      simp only [LinearEquiv.coe_toEquiv,he]
      exact RealWall.normal_transport _ _ _ _ (ho (c a b)) (ho b)
    conjugate := hc
    finite := fun _ ↦ Set.toFinite _ }
  exact ⟨S,rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem integral_mem (S : WallSystem B.Weight (R.integralRoots μ))
    (h : ∀ a, S.act a = (R.reflect a.val).toEquiv)
    (w : R.weyl) (hw : w ∈ R.integralGroup μ) : w.val.toEquiv ∈ S.group := by
  refine Subgroup.closure_induction (motive := fun (g : R.weyl) _ ↦ g.val.toEquiv ∈ S.group)
    ?_ S.group.one_mem (fun _ _ _ _ hu hv ↦ S.group.mul_mem hu hv)
      (fun _ _ hu ↦ S.group.inv_mem hu) hw
  rintro _ ⟨a,ha,rfl⟩
  have he := S.act_mem (⟨a,ha⟩ : R.integralRoots μ)
  rw [h] at he
  exact he

/-- Dominance uses only integral pairings. The other coroot values
may be arbitrary complex numbers. -/
theorem integral_chamber (hr : R.RegularWeight μ) (hd : R.DominantWeight μ)
    (w : R.weyl) (hw : w ∈ R.integralGroup μ) (hne : w ≠ 1) :
    ∃ a : R.integralRoots μ, R.realTest μ a (w.val μ) < 0 := by
  obtain ⟨S,hb,ha,hv⟩ := R.integral_system μ hr hd
  by_contra! hn
  have he := S.chamber_free (R.integral_mem μ S ha w hw) (fun a ↦ by
    rw [hb,hv]
    exact div_nonneg (hn a) (R.realTest_pos μ hr hd a).le)
  apply hne
  apply Subtype.ext
  exact LinearEquiv.ext fun x ↦ DFunLike.congr_fun he x

end Flag.Roots
end BMSZ.Counting.Continuation.AV
