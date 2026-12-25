import CombUnipotent.Orbit.QuaternionicLine

/-! # Determinant induction on a quaternionic quotient -/

noncomputable section

namespace BMSZ.Orbit.JSquare
open Module LinearMap Hermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : V →ₗ⋆[ℂ] V}
  {x : V} {f : V ≃ₗ[ℂ] V} {a : ℂ}

theorem quotient (hj : JSquare true J) {P : Submodule ℂ V} (hp : Stable J P) :
    JSquare true (P.mapQ P J hp) := by
  intro y
  obtain ⟨x,rfl⟩ := P.mkQ_surjective y
  change P.mkQ (J (J x)) = _
  rw [hj,map_smul]

theorem inverse (hf : Intertwines J J f.toLinearMap) :
    Intertwines J J f.symm.toLinearMap := by
  intro x
  change J (f.symm x) = f.symm (J x)
  apply f.injective
  rw [f.apply_symm_apply,← show J (f (f.symm x)) = f (J (f.symm x)) from hf _,f.apply_symm_apply]

variable [FiniteDimensional ℂ V]

theorem quotient_inverse (hf : Intertwines J J f.toLinearMap) {P : Submodule ℂ V}
    (hp : Stable J P) (hs : ∀ x ∈ P, f.symm x ∈ P) :
    ∃ g : (V ⧸ P) ≃ₗ[ℂ] (V ⧸ P), Intertwines (P.mapQ P J hp) (P.mapQ P J hp) g.toLinearMap ∧
      ∀ x, g (P.mkQ (f x)) = P.mkQ x := by
  let B := P.mapQ P f.symm.toLinearMap hs
  have hb (x : V) : B (P.mkQ (f x)) = P.mkQ x := by
    change P.mkQ (f.symm (f x)) = _
    rw [f.symm_apply_apply]
  have hsur : Function.Surjective B := by
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    exact ⟨_,hb x⟩
  refine ⟨LinearEquiv.ofBijective B ⟨injective_iff_surjective.mpr hsur,hsur⟩,?_,hb⟩
  intro y
  obtain ⟨x,rfl⟩ := P.mkQ_surjective y
  exact congrArg P.mkQ (inverse hf x)

theorem quotient_step (hj : JSquare true J) (hf : Intertwines J J f.toLinearMap)
    (ha : f x = a • x) (hx : x ≠ 0) :
    let P := range (line J x)
    ∃ (K : (V ⧸ P) →ₗ⋆[ℂ] (V ⧸ P)) (g : (V ⧸ P) ≃ₗ[ℂ] (V ⧸ P)),
      JSquare true K ∧ Intertwines K K g.toLinearMap ∧
      LinearMap.det f.toLinearMap * LinearMap.det g.toLinearMap = Complex.normSq a := by
  let P := range (line J x)
  have hn : a ≠ 0 := fun he ↦ hx (f.injective (by rw [ha,he,zero_smul,map_zero]))
  have he : f.symm x = a⁻¹ • x := by
    apply f.injective
    rw [f.apply_symm_apply,map_smul,ha,inv_smul_smul₀ hn]
  have hs : ∀ y ∈ P, f.symm y ∈ P := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(eigenpair (inverse hf) he v).symm⟩
  obtain ⟨g,hg,hb⟩ := quotient_inverse hf (hj.line_stable x) hs
  obtain ⟨A,hA,hdet⟩ := hj.eigenplane hf ha hx
  exact ⟨_,g,hj.quotient (hj.line_stable x),hg,
    (det_exact P.mkQ P.mkQ_surjective P.ker_mkQ f.toLinearMap A g.toLinearMap hA hb).trans hdet⟩

end BMSZ.Orbit.JSquare
