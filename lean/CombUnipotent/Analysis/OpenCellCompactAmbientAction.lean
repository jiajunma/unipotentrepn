import CombUnipotent.Analysis.OpenCellCompactScalarSource

/-! # Ambient compact-picture action and its dual -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
variable {K H U V : Type*} [Group H] [TopologicalSpace K] [Group K]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {i : K →* H} {π : H →* (U →L[ℂ] U)} {σ : H →* (V →L[ℂ] V)} {B : Pairing U V}
  {l : U →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {dk : Measure K}

/-- A common regularity class (e.g. smooth scalar functions on a compact
group), stable under conjugation. The opposite restrictions have conjugate
stabilizer character. -/
def FullScalar (l : U →L[ℂ] C(K,ℂ)) (S : Subgroup K) (a : S → ℂ)
    (D : Set C(K,ℂ)) : Prop :=
  ∀ f, f ∈ Set.range l ↔ f ∈ D ∧ ∀ s : S, ∀ k, f (s.val*k) = a s * f k

omit [IsTopologicalAddGroup U] [IsTopologicalAddGroup V] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] in
theorem FullScalar.opposite {S : Subgroup K} {a b : S → ℂ} {D : Set C(K,ℂ)}
    (h : FullScalar l S a D) (h' : FullScalar r S b D)
    (hd : ∀ f ∈ D, star f ∈ D) (ha : ∀ s, b s = conj (a s)) :
    Opposite l r := by
  intro x
  obtain ⟨hx,he⟩ := (h (l x)).mp (Set.mem_range_self x)
  refine subset_closure ((h' _).mpr ⟨hd _ hx,fun s k ↦ ?_⟩)
  change conj (l x (s.val*k)) = b s * conj (l x k)
  rw [he,map_mul,ha]

/-- Group-level compact model for the full ambient group, distinct
from its two commuting subgroups. -/
structure AmbientAction (dk : Measure K) (i : K →* H)
    (π : H →* (U →L[ℂ] U)) (σ : H →* (V →L[ℂ] V))
    (l : U →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ)) : Prop where
  opposite : Opposite l r
  opposite' : Opposite r l
  translate : ∀ k x, l (π (i k) x) 1 = l x k
  left : ∀ x, Continuous fun k ↦ π (i k) x
  right : ∀ x, Continuous fun k ↦ σ (i k) x
  action : ∀ g, ∃ (b : Change dk) (a c : K → ℂ), (∀ k, a k * c k = ↑(b.jac k)) ∧
    (∀ x k, l (π g x) k = a k * l x (b.move k)) ∧
    (∀ y k, r (σ g y) k = c k * r y (b.move k))

omit [CompactSpace K] in
theorem AmbientAction.adjoint (b : AmbientAction dk i π σ l r) (g x y) :
    (∫ k, l (π g x) k * r y k ∂dk) = ∫ k, l x k * r (σ g⁻¹ y) k ∂dk := by
  obtain ⟨u,a,c,h₀,h₁,h₂⟩ := b.action g
  have he : σ g (σ g⁻¹ y) = y := by
    change (σ g * σ g⁻¹) y = y
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have e (k) : r y k = c k * r (σ g⁻¹ y) (u.move k) := by
    simpa only [he] using h₂ (σ g⁻¹ y) k
  simp_rw [h₁,e]
  exact pairing_invariant u a c h₀ (l x).continuous.measurable
    (r (σ g⁻¹ y)).continuous.measurable

end Compact
end BMSZ.Analysis.OpenCell
