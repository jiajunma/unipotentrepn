import CombUnipotent.Theory.GoodIntegralOscillatorCWSchur

/-! # Finite-rank traces without a basis of the Fréchet space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
namespace FiniteTrace
open LinearMap
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def onSpace (p : Module.End ℂ E) {M : Submodule ℂ E} (h : p.range ≤ M) :
    Module.End ℂ M :=
  (p.codRestrict M (fun x ↦ h ⟨x,rfl⟩)).comp M.subtype

def tr (p : Module.End ℂ E) := trace ℂ p.range (onSpace p le_rfl)

theorem enlarge (p : Module.End ℂ E) {M : Submodule ℂ E} [FiniteDimensional ℂ M]
    (h : p.range ≤ M) : tr p = trace ℂ M (onSpace p h) := by
  have := Submodule.finiteDimensional_of_le h
  exact trace_comp_comm' (Submodule.inclusion h) (p.rangeRestrict.comp M.subtype)

theorem add (p q : Module.End ℂ E)
    [FiniteDimensional ℂ p.range] [FiniteDimensional ℂ q.range] :
    tr (p + q) = tr p + tr q := by
  let M := p.range ⊔ q.range
  have hp : p.range ≤ M := le_sup_left
  have hq : q.range ≤ M := le_sup_right
  have h : (p + q).range ≤ M := range_add_le p q
  have he : onSpace (p+q) h = onSpace p hp + onSpace q hq := rfl
  rw [enlarge p hp,enlarge q hq,enlarge _ h,he,map_add]

theorem range_smul (z : ℂ) (p : Module.End ℂ E) :
    (z • p).range ≤ p.range := by
  rintro _ ⟨x,rfl⟩
  exact p.range.smul_mem z ⟨x,rfl⟩

theorem smul (z : ℂ) (p : Module.End ℂ E) [FiniteDimensional ℂ p.range] :
    tr (z • p) = z * tr p := by
  have h : onSpace (z • p) (range_smul z p) = z • onSpace p le_rfl := rfl
  rw [enlarge _ (range_smul z p),h,map_smul,smul_eq_mul]
  rfl

variable [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℂ F] [T2Space F]

/-- The finite-dimensional image of the restricted operator is already
closed, so a dense injective intertwiner preserves the two traces. -/
theorem dense (p : E →L[ℂ] E) (q : F →L[ℂ] F) (f : E →L[ℂ] F)
    [FiniteDimensional ℂ p.range] (hi : Function.Injective f) (hd : DenseRange f)
    (he : ∀ x, f (p x) = q (f x)) : tr p.toLinearMap = tr q.toLinearMap := by
  let t : p.range →ₗ[ℂ] q.range :=
    f.toLinearMap.restrict fun _ ⟨x,hx⟩ ↦ ⟨f x,(he x).symm.trans (congrArg f hx)⟩
  have hs : Function.Surjective t := by
    rintro ⟨_,x,rfl⟩
    let S := p.range.map f.toLinearMap
    have hS : IsClosed (S : Set F) := S.isClosed_of_finiteDimensional
    have hx : q x ∈ S := hd.induction_on x (p := fun y ↦ q y ∈ S)
      (hS.preimage q.continuous) fun y ↦ ⟨p y,⟨y,rfl⟩,he y⟩
    obtain ⟨w,hw,hx⟩ := hx
    exact ⟨⟨w,hw⟩,Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective t
    ⟨fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)),hs⟩
  have hc : e.conj (onSpace p.toLinearMap le_rfl) = onSpace q.toLinearMap le_rfl := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (onSpace p.toLinearMap le_rfl (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    exact Subtype.ext (he x)
  exact (trace_conj' _ e).symm.trans (congrArg (trace ℂ _) hc)

end FiniteTrace
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
