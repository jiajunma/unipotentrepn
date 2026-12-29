import CombUnipotent.Orbit.ParabolicLeadingOrbit

/-! # Returning to the leading coordinate S of JAMS A.4 -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

namespace WittData
variable (Z : WittData C D H)
variable {S S' : W →ₗ[ℂ] V}

/-- The perfect pairing identifies S with A = -S*. -/
def adjointEquiv : (V →ₗ[ℂ] U) ≃ₗ[ℂ] (W →ₗ[ℂ] V) := by
  let F : (V →ₗ[ℂ] U) →ₗ[ℂ] (W →ₗ[ℂ] V) := {
    toFun := offDiagonal C D
    map_add' := by
      intro B R
      ext z
      apply sub_eq_zero.mp
      apply C.nondegenerate.2
      intro x
      simp only [map_sub,offDiagonal_spec,LinearMap.add_apply,map_add]
      ring
    map_smul' := by
      intro c B
      ext z
      apply sub_eq_zero.mp
      apply C.nondegenerate.2
      intro x
      simp only [map_sub,offDiagonal_spec,LinearMap.smul_apply,map_smul,RingHom.id_apply,
        smul_eq_mul]
      ring }
  have hi : Function.Injective F := ker_eq_bot.mp <| eq_bot_iff.mpr fun B hb ↦ by
    apply LinearMap.ext
    intro v
    apply Z.perfect
    intro w
    have h := offDiagonal_spec C D B v w
    rw [show offDiagonal C D B = 0 from mem_ker.mp hb,LinearMap.zero_apply,map_zero] at h
    exact neg_eq_zero.mp h.symm
  have hd : finrank ℂ (V →ₗ[ℂ] U) = finrank ℂ (W →ₗ[ℂ] V) := by
    rw [finrank_linearMap,finrank_linearMap,Z.dim,mul_comm]
  exact LinearEquiv.ofBijective F
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

theorem adjoint_apply (B : V →ₗ[ℂ] U) : Z.adjointEquiv B = offDiagonal C D B := rfl

theorem adjoint_inverse (S : W →ₗ[ℂ] V) : offDiagonal C D (Z.adjointEquiv.symm S) = S :=
  Z.adjointEquiv.apply_symm_apply S

theorem adjoint_real (hs : RowType C s 0) (hS : Intertwines Z.right C.J S) :
    Intertwines C.J Z.left (Z.adjointEquiv.symm S) := by
  let B := Z.adjointEquiv.symm S
  have h (v w) : C.B v (S w) = -D (B v) w := by
    have h := offDiagonal_spec C D B v w
    rw [show offDiagonal C D B = S from Z.adjoint_inverse S] at h
    exact h
  intro x
  apply sub_eq_zero.mp
  apply Z.perfect
  intro w
  obtain ⟨y,rfl⟩ := (Z.right_sq hs).surjective w
  change D (Z.left (B x) - B (C.J x)) (Z.right y) = 0
  rw [map_sub,LinearMap.sub_apply,Z.pairing,sub_eq_zero]
  apply neg_injective
  rw [← h,← hS,C.B_J,h,map_neg]

def IsMaximal (N : Module.End ℂ V) (s : Kind) (S : W →ₗ[ℂ] V) :=
  Intertwines Z.right C.J S ∧ MaxLeading (orthogonal s) C N (Z.adjointEquiv.symm S)

def SameLeading (N : Module.End ℂ V) (S S' : W →ₗ[ℂ] V) :=
  LeadingOrbit C D H N (Z.adjointEquiv.symm S) (Z.adjointEquiv.symm S')

theorem prop_A_4_b (hs : RowType C s 0) (hn : RealElement C N)
    (hk : finrank ℂ (ker N) ≤ finrank ℂ U)
    (hS : Z.IsMaximal N s S) (hS' : Z.IsMaximal N s S') :
    Z.SameLeading N S S' :=
  Z.transitive hs hn hk (Z.adjoint_real hs hS.1) hS.2 (Z.adjoint_real hs hS'.1) hS'.2

end WittData
end BMSZ.Orbit.Parabolic
