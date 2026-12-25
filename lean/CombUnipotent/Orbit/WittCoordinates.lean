import CombUnipotent.Orbit.Rebase

/-!
# Appendix A, (A.2), from the given isotropic subspace

We construct both the linear equivalence and the classical space in Witt
coordinates. The pairing and all three semilinear operators are restrictions
of the original form and operator.
-/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Hermitian Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {P : Submodule ℂ V}

abbrev Blocks (C : ClassicalSpace V) (P : Submodule ℂ V) :=
  P × middle C P × opposite C P

def pair (C : ClassicalSpace V) (P : Submodule ℂ V) : P →ₗ[ℂ] (opposite C P) →ₗ[ℂ] ℂ :=
  C.B.compl₁₂ P.subtype (opposite C P).subtype

theorem pair_apply (x : P) (y : opposite C P) : pair C P x y = C.B x y := rfl

def assembleSpace (C : ClassicalSpace V) (P : Submodule ℂ V) : Blocks C P →ₗ[ℂ] V :=
  P.subtype.coprod ((middle C P).subtype.coprod (opposite C P).subtype)

theorem assemble_apply (x : Blocks C P) :
    assembleSpace C P x = x.1.val + (x.2.1.val + x.2.2.val) := rfl

variable [FiniteDimensional ℂ V]

theorem onto (hp : Isotropic C P) : Function.Surjective (assembleSpace C P) := by
  intro x
  have hx : x ∈ (P ⊔ opposite C P) ⊔ middle C P := by
    rw [middle,hp.plane.compl.sup_eq_top]; trivial
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩),by rw [assemble_apply]; dsimp; abel⟩

def coordinates (hp : Isotropic C P) : Blocks C P ≃ₗ[ℂ] V := by
  have hd : finrank ℂ (Blocks C P) = finrank ℂ V := by
    unfold Blocks; rw [finrank_prod,finrank_prod,opposite_dim]
    have := hp.dimension; omega
  exact LinearEquiv.ofBijective (assembleSpace C P)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank hd).mpr hp.onto,hp.onto⟩

theorem coordinates_apply (hp : Isotropic C P) (x : Blocks C P) :
    hp.coordinates x = x.1.val + (x.2.1.val + x.2.2.val) := rfl

theorem axis_eq (hp : Isotropic C P) :
    (axis P (middle C P) (opposite C P)).map hp.coordinates.toLinearMap = P := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change hp.coordinates y ∈ P
    rw [coordinates_apply,mem_axis.mp hy]
    simp
  · intro hx
    exact ⟨(⟨x,hx⟩,0,0),mem_axis.mpr rfl,by
      change hp.coordinates _ = x
      simp [coordinates_apply]⟩

theorem bilinear (hp : Isotropic C P) (x y : Blocks C P) :
    C.B (hp.coordinates x) (hp.coordinates y) = witt hp.adapted.space (pair C P) x y := by
  have l (u : P) (v : middle C P) : C.B u v = 0 := v.prop _ (Submodule.mem_sup_left u.prop)
  have r (w : opposite C P) (v : middle C P) : C.B w v = 0 :=
    v.prop _ (Submodule.mem_sup_right w.prop)
  have l' (v : middle C P) (u : P) : C.B v u = 0 := by rw [C.B_swap,l,mul_zero]
  have r' (v : middle C P) (w : opposite C P) : C.B v w = 0 := by rw [C.B_swap,r,mul_zero]
  change _ = C.B x.1 y.2.2 + C.B x.2.1 y.2.1 + C.ε * C.B y.1 x.2.2
  simp only [coordinates_apply,map_add,LinearMap.add_apply,hp.null _ x.1.prop _ y.1.prop,
    hp.partner.null _ x.2.2.prop _ y.2.2.prop,l,r,l',r',zero_add,add_zero]
  rw [C.B_swap y.1.val x.2.2.val]; abel

/-- The Witt data used by the matrix induction theorems are constructed
for every real isotropic subspace, without a choice of basis. -/
def wittData (hp : Isotropic C P) :
    WittData hp.adapted.space (pair C P) (C.rebase hp.coordinates) where
  left := hp.real.op
  right := hp.partner.real.op
  form := hp.bilinear
  action x := by
    apply hp.coordinates.injective
    rw [← (C.rebase_preserves hp.coordinates).real,coordinates_apply,coordinates_apply,map_add,map_add]
    rfl
  symmetry := rfl
  dot := rfl

theorem witt_signature (hp : Isotropic C P) :
    (C.rebase hp.coordinates).gradingSignature = C.gradingSignature :=
  (C.rebase_preserves hp.coordinates).signature

end BMSZ.Orbit.Isotropic
