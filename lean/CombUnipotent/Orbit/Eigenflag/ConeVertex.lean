import CombUnipotent.Orbit.Eigenflag.ConeEquations

/-! # Radical at the cone vertex from avoidance on geometric points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

/-- Point test for containment in a radical, also when the zero
locus of the ideal is empty. -/
theorem radical_of_points (k : Type) [Field k] [IsAlgClosed k]
    {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {I J : Ideal B}
    (h : ∀ y : B →ₐ[k] k, J ≤ RingHom.ker y.toRingHom → I ≤ RingHom.ker y.toRingHom) :
    I ≤ J.radical := by
  let F := {y : B →ₐ[k] k // J ≤ RingHom.ker y.toRingHom}
  have he : ∀ y : B →ₐ[k] k, J ≤ RingHom.ker y.toRingHom ↔ ∃ z : F, z.val = y := by
    intro y
    exact ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.prop⟩
  rw [fibre_radical (x := fun z : F ↦ z.val) he]
  exact le_iInf fun y ↦ h y.val y.prop

theorem cone_fibre_point (y : MvPolynomial σ R →ₐ[k] k)
    (hy : (RingHom.ker x.toRingHom).map C ≤ RingHom.ker y.toRingHom) :
    y = cone_eval x (fun i ↦ y (X i)) := by
  let f := IsScalarTower.toAlgHom k R (MvPolynomial σ R)
  have he := (over_point_iff f x y).mp hy
  exact cone_eval_ext y (fun a ↦ DFunLike.congr_fun he a)

/-- A single projective hyperplane avoiding the geometric fibre
gives the radical inclusion used in homogeneous reduction. -/
theorem cone_closed.vertex [IsAlgClosed k] [Algebra.FiniteType k R] [Finite σ]
    (hc : cone_closed S) {h : MvPolynomial σ R}
    (hh : ∀ z, (x,z) ∈ S → z ≠ 0 → cone_eval x z h ≠ 0) :
    vertex_fibre (cone_equations S) (RingHom.ker x.toRingHom) h := by
  apply radical_of_points k
  intro y hy
  rw [sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem] at hy
  obtain ⟨⟨hi,hz⟩,he⟩ := hy
  let z := fun i ↦ y (X i)
  have ht : y = cone_eval x z := cone_fibre_point y he
  have h0 : z = 0 := by
    rw [ht] at hi hz
    exact by_contra fun hn ↦ hh z (hc x z hi) hn hz
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact congrFun h0 i

end BMSZ.Orbit.Eigenflag
