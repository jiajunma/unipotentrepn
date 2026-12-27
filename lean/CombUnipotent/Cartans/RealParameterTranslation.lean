import CombUnipotent.Cartans.RealParameterCoherent

/-! # Tensor recursions under affine restriction of a coherent family -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module
variable {L M V : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal-character blocks and the tensor operators of Definition 3.2.
The multiset of weights counts each weight with its multiplicity. -/
structure System (L V : Type) [AddCommGroup L] [AddCommGroup V] [Module ℂ V] where
  block : L → Submodule ℂ V
  F : Type
  weights : F → Multiset L
  tensor : F → V →ₗ[ℂ] V

namespace System
variable (P : System L V) (Q : System M V)

def space : Submodule ℂ (L → V) where
  carrier := {x | (∀ ν, x ν ∈ P.block ν) ∧ ∀ f ν, P.tensor f (x ν) =
    ((P.weights f).map (fun β ↦ x (ν+β))).sum}
  zero_mem' := ⟨fun ν ↦ (P.block ν).zero_mem, fun f ν ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨fun ν ↦ (P.block ν).add_mem (hx ν) (hy ν), fun f ν ↦ ?_⟩
    simp only [Pi.add_apply, map_add, hx' f ν, hy' f ν, Multiset.sum_map_add]
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨fun ν ↦ (P.block ν).smul_mem c (hx ν), fun f ν ↦ ?_⟩
    simp only [Pi.smul_apply, map_smul, hx' f ν, Multiset.smul_sum, Multiset.map_map]
    rfl

def evaluation (ν : L) : P.space →ₗ[ℂ] P.block ν where
  toFun F := ⟨F.val ν, F.property.1 ν⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (a : L) (j : M →+ L)

/-- The weights of a tensor operator on the subcoset are translated through
the inclusion of the smaller lattice. -/
structure Inclusion where
  block (μ : M) : Q.block μ = P.block (a + j μ)
  lift : Q.F → P.F
  tensor (f : Q.F) : Q.tensor f = P.tensor (lift f)
  weights (f : Q.F) : P.weights (lift f) = (Q.weights f).map j

variable {P Q a j} (D : P.Inclusion Q a j)
include D

theorem Inclusion.compatible : Compatible a j P.space Q.space := by
  intro x hx
  constructor
  · intro μ
    rw [D.block]
    exact hx.1 _
  · intro f μ
    have he := hx.2 (D.lift f) (a + j μ)
    rw [D.weights, Multiset.map_map] at he
    rw [D.tensor]
    simpa only [Function.comp_def, restrict, map_add, add_assoc] using he

theorem Inclusion.isomorphism (μ : M)
    (hp : Function.Bijective (P.evaluation (a + j μ)))
    (hq : Function.Bijective (Q.evaluation μ)) :
    Function.Bijective (map D.compatible) := by
  refine bijective_of_regular D.compatible μ (fun _ _ h ↦ hp.1 (Subtype.ext h))
    (fun _ _ h ↦ hq.1 (Subtype.ext h)) ?_
  intro G
  have h : G.val μ ∈ P.block (a + j μ) := D.block μ ▸ G.property.1 μ
  obtain ⟨F,hF⟩ := hp.2 ⟨_, h⟩
  exact ⟨F, congrArg Subtype.val hF⟩

end System

end BMSZ.Counting.RealTorus.Coherent
