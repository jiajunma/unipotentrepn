import CombUnipotent.Annihilator.IntegralActions

/-! # Counting 3.8 before separating the variables -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]


theorem harmonic_left (u : R.weyl) (ν : B.Weight) :
    Harmonic (R.onPoint (u.val lam)) (Z.numerator P c lam u (Z.order P c lam u) ν) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  have e (d : ℕ) : Z.numerator P c lam u d ν =
      fun x ↦ ∑ v, (Z.jantzen P c lam u v : ℂ) * (v.val ν x)^d :=
    funext fun x ↦ Z.eq_3_10 P c lam u d x ν
  rw [e]
  refine Harmonic.of_orbit (fun v ↦ (Z.jantzen P c lam u v : ℂ)) (fun v ↦ v.val ν)
    (u.val ν) ?_ _ ?_
  · intro v hv
    have hm : u⁻¹*v ∈ R.integralGroup lam := by
      by_contra h
      exact hv (by rw [Z.lemma_3_5 P c lam u v h,Int.cast_zero])
    refine ⟨⟨_,R.conjugate_integral lam Q R.root_geometry u v hm⟩,funext fun x ↦ ?_⟩
    change v.val ν x = u.val ν (R.transpose (v*u⁻¹) x)
    rw [R.transpose_eval]
    change _ = v.val (u.val.symm (u.val ν)) x
    rw [LinearEquiv.symm_apply_apply]
  intro k hk x
  exact (Z.eq_3_10 P c lam u k x ν).symm.trans
    (congrFun ((Z.first P c lam u).1 k hk ν) x)

theorem harmonic_right (u : R.weyl) (x : B.h) :
    Harmonic (R.onWeight lam) (fun ν ↦ Z.numerator P c lam u (Z.order P c lam u) ν x) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  simp_rw [Z.eq_3_10]
  refine Harmonic.of_orbit (fun v ↦ (Z.jantzen P c lam u v : ℂ)) (R.weightForm x)
    (R.weightForm x u) ?_ _ ?_
  · intro v hv
    have hm : u⁻¹*v ∈ R.integralGroup lam := by
      by_contra h
      exact hv (by rw [Z.lemma_3_5 P c lam u v h,Int.cast_zero])
    refine ⟨⟨_,hm⟩,funext fun ν ↦ ?_⟩
    change v.val ν x = u.val (u.val.symm (v.val ν)) x
    rw [LinearEquiv.apply_symm_apply]
  intro k hk ν
  exact (Z.eq_3_10 P c lam u k x ν).symm.trans
    (congrFun ((Z.first P c lam u).1 k hk ν) x)

end Standards
end BMSZ.Counting.Continuation.AV
