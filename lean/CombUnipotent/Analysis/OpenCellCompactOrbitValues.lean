import CombUnipotent.Analysis.OpenCellCompactOrbitNormalize

/-! # Transition factors from normalized parabolic covariance -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}
variable {F V : Type*}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  {f : F → H → ℂ} {v : V → H → ℂ}


/-- Scalar sections before restriction, together with their two pointwise
restrictions to the ambient compact group and the target subgroup. -/
structure Values (P : Subgroup J) (i : K →* J) (b : H →* J)
    (l : F →L[ℂ] C(K,ℂ)) (f : F → H → ℂ) where
  value : F → J → ℂ
  scalar : J → ℂ
  left : ∀ t ∈ P, ∀ x y, value x (t*y) = scalar t * value x y
  compact : ∀ x k, value x (i k) = l x k
  target : ∀ x h, value x (b h) = f x h

namespace Values
variable (L : Values P i b l f) (U : Values P i b r v) (R : OrbitModel P p i δ dk)
  (h : ∀ t ∈ P, L.scalar t * U.scalar t = (δ t : ℂ))

include R L in
theorem compare {x : J} {k : K} (e : p x = p (i k)) (y : F) :
    L.value y x = L.scalar (x * (i k)⁻¹) * l y k := by
  rw [← L.compact,← L.left _ ((R.quotient _ _).mp e),inv_mul_cancel_right]

include R L U h in
theorem product {x : J} {k : K} (e : p x = p (i k)) :
    L.scalar (x * (i k)⁻¹) * U.scalar (x * (i k)⁻¹) = (δ x : ℂ) := by
  rw [h _ ((R.quotient _ _).mp e),R.ratio e,R.one,mul_one]

include R L U h in
theorem fibre (k k') (e : (p ∘ i) k = (p ∘ i) k') (x y) :
    l x k * r y k = l x k' * r y k' := by
  rw [← L.compact,← U.compact,L.compare R e,U.compare R e,mul_mul_mul_comm,
    L.product U R h e,R.one,NNReal.coe_one,Complex.ofReal_one,one_mul]

include R L U h in
theorem transition (D : Double P δ a b m)
    (k : K) (z : X × G) (e : (p ∘ i) k = (p ∘ lift a b j) z) :
    ∃ c d : ℂ, c*d = (δ (lift a b j z) : ℂ) ∧
      (∀ x, restrict m j f x z = c*l x k) ∧ (∀ y, restrict m j v y z = d*r y k) := by
  have e' := (cell_lift R D (j := j) z).trans e.symm
  refine ⟨_,_,?_,fun x ↦ (L.target x _).symm.trans (L.compare R e' x),
    fun y ↦ (U.target y _).symm.trans (U.compare R e' y)⟩
  rw [L.product U R h e',weight_lift R D]

end Values

end Compact
end BMSZ.Analysis.OpenCell
