import CombUnipotent.Analysis.IntegralMarkOrbitBottom

/-! # Matching graded primitive data by a linear intertwiner -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


def SameRows (C : ClassicalSpace V) (D : ClassicalSpace W)
    (x : Module.End ℂ V) (y : Module.End ℂ W) :=
  ∀ n a, a = 1 ∨ a = -1 →
    finrank ℂ (C.kernelEndPiece x n a) = finrank ℂ (D.kernelEndPiece y n a)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem dim_head (hx : x ∈ C.p) (hy : y ∈ D.p) (h : SameRows C D x y)
    (hu : GradedHead C x n U) (hz : GradedHead D y n Z) (ha : a*a = 1) :
    finrank ℂ (Grade C U a) = finrank ℂ (Grade D Z a) := by
  have he : topGrade n (topGrade n a) = a := by
    rw [topGrade,topGrade,← mul_assoc,neg_one_square,one_mul]
  have h' := (hu.equiv hx (topGrade_sq ha n)).finrank_eq.trans
    ((h n _ (mul_self_eq_one_iff.mp (topGrade_sq ha n))).trans
      (hz.equiv hy (topGrade_sq ha n)).finrank_eq.symm)
  rwa [he] at h'

theorem match_head (hx : x ∈ C.p) (hy : y ∈ D.p) (h : SameRows C D x y)
    (hu : GradedHead C x n U) (hz : GradedHead D y n Z) :
    ∃ i : U ≃ₗ[ℂ] Z, ∀ u : U,
      D.S (i u).val = (i ⟨C.S u.val,hu.stable _ u.prop⟩).val := by
  let l := LinearEquiv.ofFinrankEq _ _ (dim_head hx hy h hu hz (show (1:ℂ)*1=1 by simp))
  let r := LinearEquiv.ofFinrankEq _ _ (dim_head hx hy h hu hz (show (-1:ℂ)*(-1)=1 by simp))
  let i := (decompose hu.stable).symm.trans ((l.prodCongr r).trans (decompose hz.stable))
  have hi (a : Grade C U 1) (b : Grade C U (-1)) :
      (i (decompose hu.stable (a,b))).val = (l a).val + (r b).val := by
    change (decompose hz.stable ((l.prodCongr r)
      ((decompose hu.stable).symm (decompose hu.stable (a,b))))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨i,fun u ↦ ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (decompose hu.stable).surjective u
  have he : (⟨C.S (decompose hu.stable (a,b)).val,hu.stable _ (decompose hu.stable (a,b)).prop⟩ :
      U) = decompose hu.stable (a,-b) := by
    apply Subtype.ext
    change C.S (a.val + b.val) = a.val + -b.val
    rw [map_add,Module.End.mem_eigenspace_iff.mp a.prop.2,
      Module.End.mem_eigenspace_iff.mp b.prop.2,one_smul,neg_one_smul]
  rw [hi,he,hi,map_add,Module.End.mem_eigenspace_iff.mp (l a).prop.2,
    Module.End.mem_eigenspace_iff.mp (r b).prop.2,one_smul,neg_one_smul,map_neg]
  rfl

theorem graded_equiv (hx : x ∈ C.p) (hy : y ∈ D.p) (hn : IsNilpotent x)
    (hn' : IsNilpotent y) (h : SameRows C D x y) :
    ∃ i : V ≃ₗ[ℂ] W, (∀ v, y (i v) = i (x v)) ∧ ∀ v, D.S (i v) = i (C.S v) := by
  choose H hH using graded_head hx
  choose K hK using graded_head hy
  choose e he using fun n ↦ match_head hx hy h (hH n) (hK n)
  let R : Jordan.Match x y := ⟨H,K,fun n ↦ (hH n).toHead,fun n ↦ (hK n).toHead,e⟩
  obtain ⟨l,hl⟩ := hn
  obtain ⟨r,hr⟩ := hn'
  have hl' : x ^ (l+r) = 0 := pow_eq_zero_of_le (by omega) hl
  have hr' : y ^ (l+r) = 0 := pow_eq_zero_of_le (by omega) hr
  obtain ⟨i,hi,hm⟩ := R.extend hl' hr'
  let P := ker ((D.S ∘ₗ i.toLinearMap) - (i.toLinearMap ∘ₗ C.S))
  have hv (v : V) : v ∈ P ↔ D.S (i v) = i (C.S v) := mem_ker.trans sub_eq_zero
  have hp : P = ⊤ := by
    apply Jordan.spans R.left hl'
    · intro v hv'
      rw [hv,← hi,hy.2,(hv _).mp hv',hx.2,map_neg,hi]
    · intro n _ v hv'
      rw [hv]
      exact (congrArg D.S (hm n ⟨v,hv'⟩)).trans
        ((he n ⟨v,hv'⟩).trans (hm n ⟨C.S v,(hH n).stable _ hv'⟩).symm)
  exact ⟨i,hi,fun v ↦ (hv v).mp (hp.symm ▸ Submodule.mem_top)⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded
