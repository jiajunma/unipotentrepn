import CombUnipotent.Howe.Intertwiner
import Mathlib.LinearAlgebra.Projection

/-!
# Commuting endomorphisms on the joint lowest space

A projection onto the span of the second compact orbit can be made
equivariant for that compact group. Every map in the first commutant
then preserves this span if the two commutants commute on the block.
This works for every vector of the block and uses the full compact actions.
-/

noncomputable section
namespace BMSZ.Howe
open MeasureTheory Module

namespace InvariantUnder

variable {K L E : Type*} [Group K] [Group L] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : K →* (E →L[ℂ] E)} {σ : L →* (E →L[ℂ] E)}
  {D : Submodule ℂ E} (h : InvariantUnder π D) (j : InvariantUnder σ D)

def Endomorphism (f : End ℂ D) : Prop :=
  ∀ k x, f (h.act k x) = h.act k (f x)

def Commuting : Prop :=
  ∀ f g : End ℂ D, h.Endomorphism f → j.Endomorphism g → ∀ x, f (g x) = g (f x)

variable {h j}

theorem Commuting.symm (a : h.Commuting j) : j.Commuting h :=
  fun f g hf hg x ↦ (a g f hg hf x).symm

theorem Equivariant.endo {f : D →ₗ[ℂ] E} (hf : h.Equivariant f) (hm : ∀ x, f x ∈ D) :
    h.Endomorphism (f.codRestrict D hm) := fun k x ↦ Subtype.ext (hf k x)

variable (h)
include h in
theorem orbit_le (v : D) : orbit π v ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact h k _ v.prop

end InvariantUnder

section Compact

variable {K L E : Type*} [Group K] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [BorelSpace L] [CompactSpace L] [SecondCountableTopology L]
  (μ : Measure L) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [NeZero μ]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  {π : K →* (E →L[ℂ] E)} {σ : L →* (E →L[ℂ] E)}
  (hc : ∀ x, Continuous fun l ↦ σ l x)
  {D : Submodule ℂ E} [FiniteDimensional ℂ D]
  (h : InvariantUnder π D) (j : InvariantUnder σ D)

include hc μ in
theorem compact_projection {N : Submodule ℂ E} (hn : InvariantUnder σ N) (i : N ≤ D) :
    ∃ T : D →ₗ[ℂ] E, j.Equivariant T ∧ (∀ x, T x ∈ N) ∧
      ∀ x : D, x.val ∈ N → T x = x.val := by
  obtain ⟨R, hr⟩ := N.exists_isCompl
  have := Submodule.finiteDimensional_of_le i
  let c : ℂ := μ.real Set.univ
  have hnz : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  let f := c⁻¹ • (N.projection R hr).comp D.subtype
  obtain ⟨T, ht, hm, he⟩ := finite_intertwiner μ hc j hn f
    (fun x ↦ N.smul_mem _ (Submodule.projection_apply_mem hr x.val))
  refine ⟨T, ht, hm, fun x hx ↦ (he x).unique ?_⟩
  intro M
  have hh (k : L) : M (σ k (f (j.act k⁻¹ x))) = c⁻¹ * M x := by
    change M (σ k (c⁻¹ • N.projection R hr (σ k⁻¹ x))) = _
    rw [Submodule.projection_apply_of_mem_left hr (hn _ _ hx), map_smul,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_smul,
      smul_eq_mul]
  simp only [hh]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const, Complex.real_smul]
  exact (mul_inv_cancel_left₀ hnz _).symm

include hc μ in
/-- An elementary replacement for classifying the joint simple summands. -/
theorem compact_cyclic (hcmt : h.Commuting j) (v : D) :
    h.Generates v D (orbit σ v) := by
  obtain ⟨T, ht, hm, he⟩ := compact_projection μ hc j (N := orbit σ v)
    (fun k _ hx ↦ orbit_stable σ v k hx) (j.orbit_le v)
  intro f hf hv
  let p := T.codRestrict D (fun x ↦ j.orbit_le v (hm x))
  have e := hcmt _ p (hf.endo hv) (ht.endo _) v
  rw [show p v = v from Subtype.ext (he v (self_mem_orbit σ v))] at e
  have hfv : f v = T ⟨f v, hv v⟩ := congrArg Subtype.val e
  exact hfv.symm ▸ hm _

end Compact
end BMSZ.Howe
