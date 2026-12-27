import CombUnipotent.Analysis.SphericalRootsProduct

/-! # The real root bracket in the normalized trace metric -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

theorem central_ray (hX : X ∈ noncompact C) (hx : Acts H 0 X) (hs : Small C R)
    (U : Lie.Positive H) : ∃ t, X = gen H t := by
  obtain ⟨x,v,hv⟩ := U.split hs hX
  obtain ⟨t,ht⟩ := regular_nonempty R
  have he : U.sum x = 0 := by
    apply entry_ext (H := H)
    intro i j
    rw [map_zero]
    by_contra hz
    have h' := U.sum_support x ht i j hz
    have hn : entry H i j (C.theta (U.sum x)) = 0 :=
      Classical.byContradiction fun hc ↦ h'.not_ge (U.theta_support x ht i j hc).le
    have hn' : i ≠ j := fun he ↦ h'.ne (congrArg (exponent H t) he)
    have hz' : entry H i j X = 0 := by
      by_contra he
      exact h'.ne (show exponent H t i = exponent H t j by
        simpa only [Pi.zero_apply,zero_add] using (acts_iff.mp hx i j he t).symm)
    have hh := congrArg (entry H i j) hv
    simp [Lie.Positive.minus_apply,hn,entry_gen,hn',hz'] at hh
    exact hz hh
  rw [U.sum_zero he,map_zero,zero_add] at hv
  exact ⟨v,hv.symm⟩

omit [FiniteDimensional ℂ V] in
theorem acts_mul (ha : Acts H χ X) (hb : Acts H ψ Y) : Acts H (χ+ψ) (X*Y) := by
  intro t
  rw [mul_assoc,hb,mul_smul_comm,← mul_assoc,ha,smul_mul_assoc,mul_assoc,
    smul_smul,Pi.add_apply,exp_add,Complex.ofReal_mul,mul_comm (exp (ψ t) : ℂ)]

omit [FiniteDimensional ℂ V] in
theorem coroot_pair (hx : Acts H χ X) (t) :
    hs C R (X * C.theta X - C.theta X * X) (gen H t) = χ t * hs C R X X := by
  have h1 : C.theta (X * C.theta X - C.theta X * X) = -(X * C.theta X - C.theta X * X) := by
    rw [map_sub,C.theta_mul,C.theta_mul,C.theta_sq,neg_sub]
  have he : LinearMap.trace ℂ V ((X * C.theta X - C.theta X * X) * gen H t) =
      -((χ t : ℂ) * LinearMap.trace ℂ V (C.theta X * X)) := by
    rw [sub_mul,map_sub, mul_assoc,LinearMap.trace_mul_comm]
    have hb : X * gen H t - gen H t * X = (χ t : ℂ) • X := hx.bracket_eq t
    rw [mul_assoc,mul_assoc,sub_eq_iff_eq_add.mp hb,mul_add,mul_smul_comm,map_add,map_smul,
      smul_eq_mul]
    ring
  rw [hs_apply,h1,neg_mul,map_neg,Complex.neg_re,neg_neg,he,Complex.neg_re,
    Complex.re_ofReal_mul,hs_apply]
  ring

theorem coroot (hX : X ∈ real C) (hx : Acts H χ X) (hc : ∀ t, χ (-t) = -χ t)
    (d : ℝ) (hd : ∀ t, χ t = d * ∑ i, P.v i * t i) (hs : Small C R)
    (U : Lie.Positive H) :
    X * C.theta X - C.theta X * X = (d * Lie.hs C R X X) • gen H P.v := by
  have hx' := theta_real hX
  have he : X * C.theta X - C.theta X * X ∈ noncompact C := by
    refine ⟨⟨C.lie_mem_g hX.1 hx'.1,?_⟩,?_⟩
    · intro x
      change C.J (X (C.theta X x) - C.theta X (X x)) = _
      rw [map_sub,hX.2 _,hx'.2 _,hx'.2 _,hX.2 _]
      rfl
    rw [map_sub,C.theta_mul,C.theta_mul,C.theta_sq,neg_sub]
  have hz : Acts H 0 (X * C.theta X - C.theta X * X) := by
    have ha := acts_mul hx (hx.theta hc)
    have hb := acts_mul (hx.theta hc) hx
    rw [add_neg_cancel] at ha
    rw [neg_add_cancel] at hb
    intro t
    rw [sub_mul,ha,hb,mul_sub,smul_sub]
  obtain ⟨v,hv⟩ := central_ray he hz hs U
  have ht : v = (d * Lie.hs C R X X) • P.v := by
    ext i
    have hh := coroot_pair hx (point i)
    rw [hv,hs_gen,hd] at hh
    simp [point,Pi.single_apply,mul_ite] at hh
    rw [hh,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hv,ht,map_smul]


end BMSZ.Analysis.Positive.ClassicalRoots.Native
