import CombUnipotent.Theory.SectionPiece
import Mathlib.RepresentationTheory.Intertwining

/-! # Topological Schur lemma from one occurring finite-multiplicity type -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Action
variable {G : Type} [Group G] {X : Action G}

/-- One occurring type of finite multiplicity suffices for the
endomorphism form of Schur's lemma. -/
structure FiniteType (X : Action G) where
  K : Subgroup G
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℂ E]
  [dim : FiniteDimensional ℂ E]
  ρ : Representation ℂ K E
  finite : FiniteDimensional ℂ (ρ.IntertwiningMap (X.act.comp K.subtype))
  occurs : Nontrivial (ρ.IntertwiningMap (X.act.comp K.subtype))

attribute [instance] FiniteType.add FiniteType.mod FiniteType.dim

namespace FiniteType
variable (t : X.FiniteType) {f : X.V →L[ℂ] X.V} (h : X.Intertwines X f)

abbrev Hom := t.ρ.IntertwiningMap (X.act.comp t.K.subtype)

def endo (h : X.Intertwines X f) : Module.End ℂ t.Hom :=
  let g : Representation.IntertwiningMap (A := ℂ) (X.act.comp t.K.subtype)
      (X.act.comp t.K.subtype) :=
    ⟨f.toLinearMap,fun k ↦ LinearMap.ext (h k.val)⟩
  { toFun := fun a ↦ g.comp a
    map_add' := fun a b ↦ by ext v;exact map_add f (a v) (b v)
    map_smul' := fun r a ↦ by ext v;exact map_smul f r (a v) }

include h t

theorem eigen : ∃ (z : ℂ) (x : X.V), x ≠ 0 ∧ f x = z • x := by
  let : FiniteDimensional ℂ t.Hom := t.finite
  let : Nontrivial t.Hom := t.occurs
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (t.endo h)
  obtain ⟨a,ha,ne⟩ := hz.exists_hasEigenvector
  obtain ⟨v,hv⟩ : ∃ v : t.E, a v ≠ 0 := by
    by_contra! hu
    exact ne (by ext v;exact hu v)
  have he := Module.End.mem_eigenspace_iff.mp ha
  exact ⟨z,a v,hv,congrArg (fun d : t.Hom ↦ d v) he⟩

theorem scalar (s : X.Simple) : ∃ z : ℂ, ∀ x, f x = z • x := by
  obtain ⟨z,x,hx,e⟩ := t.eigen h
  let A := f - z • ContinuousLinearMap.id ℂ X.V
  have ker (v : X.V) : v ∈ A.ker ↔ f v = z • v :=
    show f v - z • v = 0 ↔ _ from sub_eq_zero
  have inv : ∀ g v, v ∈ A.ker → X.act g v ∈ A.ker := by
    intro g v hv
    rw [ker,h,(ker v).mp hv,map_smul]
  rcases s.2 _ A.isClosed_ker inv with u|u
  · have hv := (ker x).mpr e
    rw [u] at hv
    exact (hx hv).elim
  · exact ⟨z,fun v ↦ (ker v).mp (u.symm ▸ Submodule.mem_top)⟩

end FiniteType
end Action

end BMSZ.Theory
