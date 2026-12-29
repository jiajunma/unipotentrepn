import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates

/-! # Reading tangent vectors on the variables -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

/-- Two tangent vectors at the formal origin agree if their
components on the finitely many variables agree. The argument
uses algebraic generation and assumes no continuity. -/
theorem series_tangent [Finite σ]
    {u v : MvPowerSeries σ K →ₐ[K] TrivSqZeroExt K K}
    (hu : ∀ a, (u a).fst = origin σ K a) (hv : ∀ a, (v a).fst = origin σ K a)
    (h : ∀ i, (u (X i)).snd = (v (X i)).snd) : u = v := by
  have e (a : MvPowerSeries σ K) (ha : a ∈ Ideal.span (Set.range X)) :
      origin σ K a = 0 ∧ u a = v a := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨constantCoeff_X _,TrivSqZeroExt.ext ((hu _).trans (hv _).symm) (h _)⟩
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,hx.1,hy.1,hx.2,hy.2,zero_add,and_self]
    | smul c x _ hx =>
      rw [smul_eq_mul,map_mul,map_mul,map_mul,hx.1,hx.2,mul_zero]
      refine ⟨rfl,TrivSqZeroExt.ext ?_ ?_⟩
      · rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul,hu,hv c]
      · rw [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_mul,hu,hv c,hv x,hx.1]
        simp
  apply AlgHom.ext
  intro a
  have ha : a - algebraMap K _ (origin σ K a) ∈ Ideal.span (Set.range X) := by
    rw [← origin_ker]
    simp [RingHom.mem_ker]
  simpa only [map_sub,AlgHom.commutes,sub_left_inj] using (e _ ha).2

end BMSZ.Orbit.Eigenflag
