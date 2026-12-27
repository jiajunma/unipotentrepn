import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Artinian.Module
import CombUnipotent.Cayley.Scalar

/-! # A finite-dimensional simple unipotent representation is trivial -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Unipotent
open MonoidAlgebra

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem trace_test {u : Module.End ℂ V} (h : ∀ v, trace ℂ V (u * v) = 0) : u = 0 := by
  apply LinearMap.ext
  intro x
  change u x = 0
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have he := h (f.smulRight x)
  have hq : u * f.smulRight x = f.smulRight (u x) := by
    ext y
    exact map_smul u (f y) x
  rwa [hq,trace_smulRight] at he

omit [FiniteDimensional ℂ V] in
theorem trace_one {u : Module.End ℂ V} (h : IsNilpotent (u-1)) :
    trace ℂ V u = trace ℂ V 1 := by
  have he := (isNilpotent_trace_of_isNilpotent h).eq_zero
  rwa [map_sub,sub_eq_zero] at he

theorem simple [Module ℂ[G] V] [IsScalarTower ℂ ℂ[G] V] [IsSimpleModule ℂ[G] V]
    (h : ∀ g, IsNilpotent (Algebra.lsmul ℂ ℂ V (of ℂ G g) - 1)) (g : G) :
    Algebra.lsmul ℂ ℂ V (of ℂ G g) = 1 := by
  apply sub_eq_zero.mp
  apply trace_test
  intro v
  obtain ⟨a,rfl⟩ := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := ℂ[G]) ℂ v
  induction a using MonoidAlgebra.induction_on with
  | of k =>
    rw [sub_mul,one_mul,← map_mul,← map_mul,map_sub,trace_one (h (g*k)),
      trace_one (h k),sub_self]
  | add a b ha hb => rw [map_add,mul_add,map_add,ha,hb,add_zero]
  | smul c a ha => rw [map_smul,mul_smul_comm,map_smul,ha,smul_zero]


theorem simple_submodule (ρ : Representation ℂ G V) [Nontrivial V] :
    ∃ W : Submodule ℂ[G] ρ.asModule, IsAtom W := by
  have : IsArtinian ℂ[G] ρ.asModule := isArtinian_of_tower ℂ inferInstance
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.symm.injective.nontrivial
  exact IsAtomic.exists_atom _

def forget (ρ : Representation ℂ G V) (W : Submodule ℂ[G] ρ.asModule) :
    W →ₗ[ℂ] V :=
  ρ.asModuleEquiv.toLinearMap.comp (W.subtype.restrictScalars ℂ)

omit [FiniteDimensional ℂ V] in
theorem forget_injective (ρ : Representation ℂ G V) (W : Submodule ℂ[G] ρ.asModule) :
    Function.Injective (forget ρ W) :=
  fun _ _ h ↦ Subtype.ext (ρ.asModuleEquiv.injective h)

omit [FiniteDimensional ℂ V] in
theorem forget_action (ρ : Representation ℂ G V) (W : Submodule ℂ[G] ρ.asModule) (g : G) (x : W) :
    forget ρ W (Algebra.lsmul ℂ ℂ W (of ℂ G g) x) = ρ g (forget ρ W x) := by
  change ρ.asModuleEquiv ((of ℂ G g) • x.val) = _
  rw [ρ.asModuleEquiv_map_smul,ρ.asAlgebraHom_of]
  rfl


omit [FiniteDimensional ℂ V] in
theorem transfer {W : Type*} [AddCommGroup W] [Module ℂ W] {p : Module.End ℂ V}
    {q : Module.End ℂ W} (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (hi : ∀ x, f (q x) = p (f x)) (h : IsNilpotent (p - 1)) : IsNilpotent (q - 1) := by
  have he (n : ℕ) (x : W) : f (((q-1)^n) x) = ((p-1)^n) (f x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
        LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,
        map_sub,hi,ih]
  obtain ⟨k,hk⟩ := h
  refine ⟨k,LinearMap.ext fun x ↦ hf ?_⟩
  rw [he,hk,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem fixed (ρ : Representation ℂ G V) [Nontrivial V] (h : ∀ g, IsNilpotent (ρ g - 1)) :
    ∃ x : V, x ≠ 0 ∧ ∀ g, ρ g x = x := by
  obtain ⟨W,hw⟩ := simple_submodule ρ
  have : IsSimpleModule ℂ[G] W := isSimpleModule_iff_isAtom.mpr hw
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (forget ρ W) (forget_injective ρ W)
  have hn (g : G) : IsNilpotent (Algebra.lsmul ℂ ℂ W (of ℂ G g) - 1) :=
    transfer _ (forget_injective ρ W) (forget_action ρ W g) (h g)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  refine ⟨forget ρ W x,((map_ne_zero_iff _ (forget_injective ρ W)).mpr hx),fun g ↦ ?_⟩
  rw [← forget_action,simple hn,one_apply_eq_self]

end Unipotent

end BMSZ.Cayley
