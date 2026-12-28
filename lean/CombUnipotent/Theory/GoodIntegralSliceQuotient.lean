import CombUnipotent.Theory.GoodIntegralSliceExistence

/-! # The quotient map and translates of the slice -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left cosets, represented using inversion and the standard quotient. -/
def pr (S : Subgroup G) (g : G) : G ⧸ S := QuotientGroup.mk g⁻¹

theorem pr_continuous : Continuous (pr S) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem pr_open : IsOpenMap (pr S) :=
  QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem pr_eq {x y : G} : pr S x = pr S y ↔ x * y⁻¹ ∈ S := by
  simp only [pr,QuotientGroup.eq,inv_inv]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem quotient (x y : G) : pr S x = pr S y ↔ ∃ s : S, x = s.val * y := by
  rw [pr_eq]
  constructor
  · exact fun h ↦ ⟨⟨x*y⁻¹,h⟩,(inv_mul_cancel_right x y).symm⟩
  · rintro ⟨s,rfl⟩
    rw [mul_inv_cancel_right]
    exact s.prop

namespace Section
variable (p : Section B S E)

def lift (i : G) (x : E) := p.u x * i
def domain (i : G) : Set (G ⧸ S) := Set.range (pr S ∘ p.lift i)
def z (i : G) : (G ⧸ S) → E := Function.invFun (pr S ∘ p.lift i)

omit [IsTopologicalGroup G] in
theorem cover (y : G ⧸ S) : ∃ i, y ∈ p.domain i := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x,hx⟩ := p.covers_one
  exact ⟨a⁻¹,x,by simp [pr,lift,hx]⟩

omit [IsTopologicalGroup G] in
theorem coord (i : G) (x : E) : p.z i (pr S (p.lift i x)) = x := by
  suffices Function.Injective (pr S ∘ p.lift i) from Function.leftInverse_invFun this x
  intro a b h
  have ht := pr_eq.mp h
  simp only [lift,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at ht
  exact p.unique _ _ ht

omit [IsTopologicalGroup G] in
theorem target (i : G) (y) (h : y ∈ p.domain i) :
    pr S (p.lift i (p.z i y)) = y :=
  Function.invFun_eq h

end Section

end Slice

end BMSZ.Theory.GoodIntegral.Directional
