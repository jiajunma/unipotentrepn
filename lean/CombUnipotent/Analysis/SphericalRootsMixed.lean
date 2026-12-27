import CombUnipotent.Analysis.SphericalRootsGram

/-! # Cancellation of the mixed term by the defining trace -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  {P : Simple R}
  {i : Fin (Module.finrank ℂ V)} {d : ℝ}

theorem Deg.kill_two (hx : Deg H P (-2) X) (hi : exponent H P.v i ≠ -2) :
    X (H.D.b i) = 0 := by
  apply H.D.b.repr.injective
  ext j
  rw [map_zero,zero_apply]
  by_contra he
  have hh := hx.shift j i he P.v
  rw [P.coroot] at hh
  apply hi
  unfold exponent at hh ⊢
  rcases top_cases P with h|h <;>
    linarith [(range P (H.spectrum.enum i)).1,(range P (H.spectrum.enum j)).2]

theorem mixed_clear (hx : Deg H P 1 X) (hz : Deg H P 2 Z) (hi : exponent H P.v i ≠ -2) :
    entry H i i (mixed C X Z) = 0 := by
  have hxx := hx.theta.mul hx.theta
  rw [show (-1:ℝ) + -1 = -2 by norm_num] at hxx
  rw [mixed,map_sub,entry_apply,entry_apply,mul_apply_eq_comp,mul_apply_eq_comp _ (C.theta Z),
    hxx.kill_two hi,hz.theta.kill_two hi]
  simp

theorem minus_two (hi : exponent H P.v i = -2) :
    top P = 2 ∧ ∀ t, exponent H t i = -P.α t := by
  have ht := (range P (H.spectrum.enum i)).1
  change -top P ≤ exponent H P.v i at ht
  rcases top_cases P with h|h
  · linarith
  refine ⟨h,fun t ↦ ?_⟩
  cases P with
  | short j =>
    unfold exponent at *
    generalize H.spectrum.enum i = u at hi ⊢
    rcases u with ⟨a,b,(_|_)⟩|z <;>
      norm_num [Weights.axis,Weights.pm,Simple.v,point,Pi.single_apply] at hi
    · simp [Weights.axis,Weights.pm,Simple.α,hi]
    split_ifs at hi <;> norm_num at hi
  | _ => norm_num [top] at h

theorem mixed_trace [FiniteDimensional ℂ V] (C : ClassicalSpace V) (X Z : Module.End ℂ V) :
    LinearMap.trace ℂ V (mixed C X Z) = 0 := by
  rw [mixed,map_sub,← C.trace_theta (Z * _),C.theta_mul,C.theta_mul,C.theta_sq,
      LinearMap.trace_mul_comm,sub_self]

theorem gram_clean [FiniteDimensional ℂ V] {r z : ℂ}
    (b : Bracket H P X r) (f : Bracket H P Z z)
    (hx : Deg H P 1 X) (hz : Deg H P 2 Z)
    {q : Coord R.rank}
    (he : ∀ j, Minor H P j → entry H j j (gram C X Z) = (exp (exponent H q j) : ℂ))
    (i) (hi : Minor H P i) :
    (exp (exponent H q i) : ℂ) = basic r z (exponent H P.v i) := by
  rw [← he i hi,gram_minor b f hx hz hi]
  suffices entry H i i (mixed C X Z) = 0 by rw [this,zero_div,add_zero]
  by_cases hl : exponent H P.v i = -2
  case neg => exact mixed_clear hx hz hl
  let s := Finset.univ.filter fun j ↦ exponent H P.v j = -2
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  have ht := mixed_trace C X Z
  rw [LinearMap.trace_eq_matrix_trace ℂ H.D.b,Matrix.trace] at ht
  have ht : (∑ j, entry H j j (mixed C X Z)) = 0 := by
    simpa only [Matrix.diag_apply,LinearMap.toMatrix_apply,entry_apply,Module.Basis.coord_apply] using ht
  have hn : ∀ j ∈ s, entry H j j (mixed C X Z) = entry H i i (mixed C X Z) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hm : Minor H P j := low_minor (by rw [hj',(minus_two hj').1])
    have ht : entry H j j (gram C X Z) = entry H i i (gram C X Z) := by
      rw [he j hm,he i hi,(minus_two hj').2,(minus_two hl).2]
    rw [gram_minor b f hx hz hm,gram_minor b f hx hz hi,hj',hl,add_right_inj] at ht
    exact (div_left_inj₀ two_ne_zero).mp ht
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j hj hs ↦
    mixed_clear hx hz (fun hf ↦ hs (Finset.mem_filter.mpr ⟨hj,hf⟩))),
    Finset.sum_congr rfl hn,Finset.sum_const,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hp.ne')


end BMSZ.Analysis.Positive.ClassicalRoots.Native
