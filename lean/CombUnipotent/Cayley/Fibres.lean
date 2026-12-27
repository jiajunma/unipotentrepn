import CombUnipotent.Cayley.Cycles

/-! # Taking ranks on an orbitwise Grothendieck group of bundles -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace KS

/-- The data used from a presentation by equivariant vector bundles.
Each generator has a base orbit and a fibre over a representative.
A relation comes from a short exact sequence on the same orbit.
The chosen set of sequences may be proper, as equivariance is extra data. -/
structure Fibres (α : Type*) where
  ι : Type
  base : ι → α
  fibre : ι → Type
  [add : ∀ i, AddCommGroup (fibre i)]
  [module : ∀ i, Module ℂ (fibre i)]
  [finite : ∀ i, FiniteDimensional ℂ (fibre i)]
  sequence : ι → ι → ι → Prop
  same : ∀ {i j k}, sequence i j k → base i = base j ∧ base j = base k
  exact : ∀ {i j k}, sequence i j k →
    ∃ (f : fibre i →ₗ[ℂ] fibre j) (g : fibre j →ₗ[ℂ] fibre k),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

attribute [instance] Fibres.add Fibres.module Fibres.finite

namespace Fibres
open Finsupp

variable {α : Type*} (B : Fibres α)

theorem rank_add {i j k : B.ι} (h : B.sequence i j k) :
    finrank ℂ (B.fibre j) = finrank ℂ (B.fibre i) + finrank ℂ (B.fibre k) := by
  obtain ⟨f,g,hf,he,hg⟩ := B.exact h
  rw [← g.finrank_range_add_finrank_ker,he.linearMap_ker_eq,finrank_range_of_inj hf,
    range_eq_top.mpr hg,finrank_top,add_comm]

def relations : Submodule ℤ (B.ι →₀ ℤ) :=
  Submodule.span ℤ {r | ∃ i j k, B.sequence i j k ∧
    r = single j 1 - (single i 1 + single k 1)}

abbrev K := (B.ι →₀ ℤ) ⧸ B.relations

def onGenerators : (B.ι →₀ ℤ) →ₗ[ℤ] α →₀ ℤ :=
  linearCombination ℤ (fun i ↦ single (B.base i) (finrank ℂ (B.fibre i) : ℤ))

theorem on_single (i : B.ι) :
    B.onGenerators (single i 1) = single (B.base i) (finrank ℂ (B.fibre i) : ℤ) := by
  rw [onGenerators,linearCombination_single,one_smul]

theorem relations_le : B.relations ≤ LinearMap.ker B.onGenerators := by
  apply Submodule.span_le.mpr
  rintro r ⟨i,j,k,h,rfl⟩
  obtain ⟨h₁,h₂⟩ := B.same h
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add,B.on_single,B.on_single,B.on_single,
    B.rank_add h,h₁,h₂,Nat.cast_add,single_add,sub_self]

/-- The rank map appearing immediately before Proposition 9.5. -/
def weak : B.K →ₗ[ℤ] α →₀ ℤ :=
  B.relations.liftQ B.onGenerators B.relations_le

theorem weak_mk (x : B.ι →₀ ℤ) :
    B.weak (B.relations.mkQ x) = B.onGenerators x := rfl

def bundle (i : B.ι) : B.K := B.relations.mkQ (single i 1)

theorem weak_bundle (i : B.ι) :
    B.weak (B.bundle i) = single (B.base i) (finrank ℂ (B.fibre i) : ℤ) :=
  B.on_single i

theorem bundle_add {i j k : B.ι} (h : B.sequence i j k) :
    B.bundle j = B.bundle i + B.bundle k := by
  rw [bundle,bundle,bundle,← map_add,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨i,j,k,h,rfl⟩

end Fibres
end KS

end BMSZ.Cayley
