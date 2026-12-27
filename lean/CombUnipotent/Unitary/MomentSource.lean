import CombUnipotent.Unitary.FullColumn

/-! # Factor a self-adjoint operator through its image with the induced source form -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

variable {A : W →ₗ⋆[ℂ] V} {B : V →ₗ⋆[ℂ] W}

namespace Moment

variable (X : Adjoint Q T) (A : W →ₗ⋆[ℂ] V) (B : V →ₗ⋆[ℂ] W) (s : W →ₗ⋆[ℂ] V)

/-- The form on the smaller space, written using any antilinear section
of B. The theorem below identifies it without the choice of section. -/
def induced (X : Adjoint Q T) (s : W →ₗ⋆[ℂ] V) : Hermitian W where
  B u v := Q.B (T (s v)) (s u)
  add u v w := by rw [map_add,Q.add_right]
  smul c u v := by simp [map_smulₛₗ,Q.smul_right]
  herm u v := by rw [Q.herm,X.adj]

variable (he : ∀ x, T x = A (B x)) (hs : ∀ u, B (s u) = u)

include he hs in
theorem induced_apply (x : V) (v : W) : (induced X s).B (B x) v = Q.B (A v) x := by
  change Q.B (T (s v)) (s (B x)) = _
  rw [X.adj,he (s (B x)),hs,← he x,← X.adj,he,hs]

include he hs in
theorem formula : Moment Q (induced X s) A B T (B.comp A) :=
  ⟨fun x y ↦ (induced_apply X A B s he hs x y).symm,he,fun _ ↦ rfl⟩

include he hs in
theorem source_regular (ha : Function.Injective A) :
    Adjoint (induced X s) (B.comp A) where
  nonsingular u hu := by
    apply ha
    rw [map_zero]
    apply X.nonsingular
    intro x
    rw [← induced_apply X A B s he hs,← Hermitian.herm,hu,map_zero]
  adj := (formula X A B s he hs).source_adj

include X in
theorem factor [FiniteDimensional ℂ V] :
    ∃ (R : Hermitian (range T)) (A : range T →ₗ⋆[ℂ] V) (B : V →ₗ⋆[ℂ] range T),
      Moment Q R A B T (B.comp A) ∧ Adjoint R (B.comp A) := by
  let e := (Module.finBasis ℂ (range T)).equivFun
  let c : range T ≃ₗ⋆[ℂ] range T := (e.trans (starLinearEquiv ℂ)).trans e.symm
  let A := (range T).subtype.comp c.symm.toLinearMap
  let B := c.toLinearMap.comp T.rangeRestrict
  have ha : Function.Injective A := Subtype.val_injective.comp c.symm.injective
  have hb : Function.Surjective B :=
    c.surjective.comp (range_eq_top.mp (range_rangeRestrict T))
  have he (x : V) : T x = A (B x) := by
    change T x = (c.symm (c (T.rangeRestrict x))).val
    rw [c.symm_apply_apply]
    rfl
  obtain ⟨s,hs⟩ := section_anti B hb
  exact ⟨induced X s,A,B,formula X A B s he hs,source_regular X A B s he hs ha⟩

end Moment

end BMSZ.TypeA.Induction
