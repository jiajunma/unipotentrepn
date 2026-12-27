import CombUnipotent.Analysis.CartanConjugacyRank

/-!
# An invertible intertwiner preserving both symmetries

Nonunit eigenvalues are paired before the fixed part. On the fixed
part the two gradings must agree as well.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
    {a b : C.realGroup} {p : End ℂ V}

theorem grade_vector (hp : ∀ v, p (C.L v) = C.L (p v)) {v : V} (hv : v ≠ 0)
    (h : p v = 0) : ∃ (x : V) (c : ℂ), x ≠ 0 ∧ p x = 0 ∧ C.S x = c • x := by
  by_cases hs : C.S v = v
  · exact ⟨v,1,hv,h,by rw [one_smul,hs]⟩
  refine ⟨C.S v - v,-1,sub_ne_zero.mpr hs,?_,?_⟩
  · rw [map_sub,grade_lift C p hp,h,map_zero,sub_zero]
  · rw [map_sub,C.S_sq,neg_one_smul,neg_sub]

variable [FiniteDimensional ℂ V]

theorem invertible_intertwiner {m : ℕ} (A : PositiveDiagonal a m)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : C.inverter * b * C.inverter⁻¹ = b⁻¹)
    (hs : Similar a.val.toLinearMap b.val.toLinearMap) :
    ∃ p : End ℂ V, Compatible a b p ∧ Function.Injective p := by
  obtain ⟨p,hp,ho⟩ := optimize a b
  have ha' := selfadjoint C ha
  have hb' := selfadjoint C hb
  have hq := hp.reverse ha hb
  have single (r : ℝ) (x : V) (hx : x ≠ 0) (hpx : p x = 0)
      (he : a.val x = (r : ℂ) • x) : r = 1 := by
    by_contra hr
    obtain ⟨y,hy,hpy,hey⟩ := matching C hs ha' hb' hp.inter hx hpx he
    have hr' := positive A hx he
    exact exclude hp ho ha hb hr' hx hy hpx hpy he hey
      (.inl (eigen_orthogonal C ha hr' hr he))
  have dual (r : ℝ) (y : V) (hy : y ≠ 0) (hpy : adj C p y = 0)
      (he : b.val y = (r : ℂ) • y) : r = 1 := by
    obtain ⟨x,hx,hpx,hex⟩ := matching C hs.symm hb' ha' hq.inter hy hpy he
    rw [adj_adj] at hpx
    exact single r x hx hpx hex
  refine ⟨p,hp,LinearMap.ker_eq_bot.mp ?_⟩
  by_contra h
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x,c,hx,hpx,hcx⟩ := grade_vector hp.grade hv' hv
  obtain ⟨y,hy,hpy,hcy⟩ := matching C (A := C.S) (D := C.S) (p := p)
    ⟨LinearEquiv.refl ℂ V,fun _ ↦ rfl⟩ (grade_sym C) (grade_sym C)
    (grade_lift C p hp.grade) hx hpx hcx
  have hex : a.val x = x := fixed C ha' (D := b.val.toLinearMap) hp.inter single x hpx
  have hey : b.val y = y := fixed C hb' (D := a.val.toLinearMap) hq.inter dual y hpy
  exact exclude hp ho ha hb (r := 1) one_pos hx hy hpx hpy
    (by rw [hex,Complex.ofReal_one,one_smul]) (by rw [hey,Complex.ofReal_one,one_smul])
    (.inr ⟨c,hcx,hcy⟩)

end BMSZ.Analysis.Polar.Conjugacy
