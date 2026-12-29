import CombUnipotent.Annihilator.ShiftLayer
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Exactness of a generalized Cartan weight at a shifted layer -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {M N : Fibre D.U} {U V : Submodule ℂ M.V}
  {ι : Type} {b : Basis ι ℂ N.V} {ω : ι → B.Weight}

def selector (b : Basis ι ℂ N.V) (ω : ι → B.Weight) (μ₀ : B.Weight) : Module.End ℂ N.V :=
  b.constr ℂ fun i ↦ if ω i = μ₀ then b i else 0

theorem EigenBasis.selector_id (h : B.EigenBasis (M := N) b ω)
    {μ₀ : B.Weight} {x : N.V} (hx : x ∈ B.spaceAt N μ₀) :
    selector (N := N) b ω μ₀ x = x := by
  rw [← decomposition b x,map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [selector,h.label hx hi]

namespace ShiftLayer
variable {τ : B.Weight} (f : ShiftLayer M N U V τ)

theorem other (h : B.EigenBasis (M := N) b ω) {φ : B.h → ℂ} {μ : B.Weight} (hne : φ ≠ ⇑μ)
    (x : V) (hx : x.val ∈ B.general M φ) :
    selector (N := N) b ω (μ-τ) (f.q x) = 0 := by
  rw [← decomposition b (f.q x),map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hd : ω i ≠ μ - τ := by
    intro he
    apply hne
    funext H
    rw [← f.label h x hx hi H,he,LinearMap.sub_apply,sub_add_cancel]
  simp [selector,hd]

theorem range_weight (hf : B.CartanFinite M) (h : B.EigenBasis (M := N) b ω) (μ : B.Weight) :
    (f.atWeight μ).range = B.spaceAt N (μ-τ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact f.image h ⟨x.val,x.prop.1⟩ x.prop.2
  let π := selector (N := N) b ω (μ-τ)
  let L := (f.atWeight μ).range
  have sub : V ≤ (L.comap (π.comp f.q)).map V.subtype := by
    refine (B.general_split M hf f.stable).trans (iSup_le fun φ ↦ ?_)
    intro z hz
    let x : V := ⟨z,hz.1⟩
    refine ⟨x,?_,rfl⟩
    change π (f.q x) ∈ L
    by_cases he : φ = ⇑μ
    · subst φ
      rw [show π (f.q x) = f.q x from h.selector_id (f.image h x hz.2)]
      exact ⟨⟨z,hz⟩,rfl⟩
    rw [show π (f.q x) = 0 from f.other h he x hz.2]
    exact L.zero_mem
  intro y hy
  obtain ⟨v,rfl⟩ := f.surj y
  obtain ⟨z,hz,he⟩ := sub v.prop
  have e : z = v := Subtype.ext he
  subst z
  change selector (N := N) b ω (μ-τ) (f.q v) ∈ L at hz
  rwa [h.selector_id hy] at hz

def ker_weight (μ : B.Weight) (le : U ≤ V) :
    (f.atWeight μ).ker ≃ₗ[ℂ] (U ⊓ B.general M μ : Submodule ℂ M.V) where
  toFun x := ⟨x.val.val,(f.kernel ⟨x.val.val,x.val.prop.1⟩).mp x.prop,x.val.prop.2⟩
  invFun y := ⟨⟨y.val,le y.prop.1,y.prop.2⟩,(f.kernel ⟨y.val,le y.prop.1⟩).mpr y.prop.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include f in
theorem dimension (hf : B.CartanFinite M) (h : B.EigenBasis (M := N) b ω)
    (le : U ≤ V) (μ : B.Weight) (hn : FiniteDimensional ℂ (B.spaceAt N (μ-τ)))
    (hu : FiniteDimensional ℂ (U ⊓ B.general M μ : Submodule ℂ M.V)) :
    FiniteDimensional ℂ (V ⊓ B.general M μ : Submodule ℂ M.V) ∧
    finrank ℂ (V ⊓ B.general M μ : Submodule ℂ M.V) =
      finrank ℂ (U ⊓ B.general M μ : Submodule ℂ M.V) + finrank ℂ (B.spaceAt N (μ-τ)) := by
  have : FiniteDimensional ℂ (f.atWeight μ).range := by rwa [f.range_weight hf h]
  have : FiniteDimensional ℂ (f.atWeight μ).ker :=
    Module.Finite.of_surjective (f.ker_weight μ le).symm.toLinearMap
      (f.ker_weight μ le).symm.surjective
  have := Module.Finite.of_surjective (f.atWeight μ).quotKerEquivRange.symm.toLinearMap
    (f.atWeight μ).quotKerEquivRange.symm.surjective
  have hv := Module.Finite.of_submodule_quotient (f.atWeight μ).ker
  refine ⟨hv,?_⟩
  have hp := (f.atWeight μ).finrank_range_add_finrank_ker
  rw [f.range_weight hf h,(f.ker_weight μ le).finrank_eq,add_comm] at hp
  exact hp.symm

end ShiftLayer
end BMSZ.Counting.Continuation.AV.Flag
