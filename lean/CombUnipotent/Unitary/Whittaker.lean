import CombUnipotent.Unitary.MaximalIff
import CombUnipotent.Fock.Scope

/-! # Generalized Whittaker spaces and conjugating the smooth dual -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

variable {G H : Type} [Group G] [Group H] {X Y : Action G}

/-- Realization of unitarity on smooth vectors. Its Hilbert completion
is not needed for the argument. -/
def Unitarizable (X : Action G) : Prop :=
  ∃ Q : Hermitian X.V, Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2) ∧
    Q.Definite 1 ⊤ ∧ ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y

structure Conjugates (X Y : Action G) where
  e : X.V ≃ₗ⋆[ℂ] Y.V
  cont : Continuous e
  inverse : Continuous e.symm
  equiv : ∀ g v, e (X.act g v) = Y.act g (e v)

theorem Conjugates.back (e : Conjugates X Y) (g : G) (v : Y.V) :
    e.e.symm (Y.act g v) = X.act g (e.e.symm v) := by
  apply e.e.injective
  rw [e.equiv,e.e.apply_symm_apply,e.e.apply_symm_apply]

/-- The two generalized Whittaker characters of a real nilpotent
parameter and its negative use the same group. At degree one the target
can be a Heisenberg representation. -/
structure Test (G : Type) [Group G] where
  U : Type
  [group : Group U]
  inc : U →* G
  osc : Bool → Action U

attribute [instance] Test.group

namespace Test
variable (D : Test G)

/-- The positive sign uses true. -/
def space (X : Action G) (b : Bool) :
    Submodule ℂ (X.V →L[ℂ] (D.osc b).V) where
  carrier := {f | ∀ u v, f (X.act (D.inc u) v) = (D.osc b).act u (f v)}
  zero_mem' := fun u v ↦ by simp
  add_mem' hf hg u v := by
    exact (congrArg₂ (· + ·) (hf u v) (hg u v)).trans (map_add _ _ _).symm
  smul_mem' c _ hf u v := by
    exact (congrArg (c • ·) (hf u v)).trans (map_smul _ _ _).symm

theorem nonzero (b : Bool) (h : Nontrivial (D.space X b)) : Nontrivial X.V := by
  obtain ⟨f,hf⟩ := exists_ne (0 : D.space X b)
  by_contra! he
  apply hf
  apply Subtype.ext
  ext v
  rw [Subsingleton.elim v 0,map_zero]
  rfl

theorem dual (e : Conjugates X Y) (k : Conjugates (D.osc true) (D.osc false))
    (h : Nontrivial (D.space X true)) : Nontrivial (D.space Y false) := by
  obtain ⟨f,hf⟩ := exists_ne (0 : D.space X true)
  let g : Y.V →L[ℂ] (D.osc false).V := {
    toLinearMap := k.e.toLinearMap.comp (f.val.toLinearMap.comp e.e.symm.toLinearMap)
    cont := k.cont.comp (f.val.continuous.comp e.inverse) }
  have hg : g ∈ D.space Y false := by
    intro u v
    change k.e (f.val (e.e.symm (Y.act (D.inc u) v))) =
      (D.osc false).act u (k.e (f.val (e.e.symm v)))
    rw [e.back,f.property u,k.equiv]
  refine ⟨⟨g,hg⟩,0,fun he ↦ hf ?_⟩
  apply Subtype.ext
  ext v
  apply k.e.injective
  have hz : g (e.e v) = 0 := DFunLike.congr_fun (congrArg Subtype.val he) (e.e v)
  change k.e (f.val (e.e.symm (e.e v))) = 0 at hz
  rw [e.e.symm_apply_apply] at hz
  exact hz.trans (map_zero k.e).symm

end Test

end BMSZ.Theory.UnitaryLift
