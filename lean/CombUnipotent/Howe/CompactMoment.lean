import CombUnipotent.Howe.CompactDetection

/-!
# One matrix moment for all vectors of a compact source

Use the finite-dimensional space of twisted matrix coefficients,
including the full continuous dual. A polynomial in inverse matrix
entries realizes evaluation at the identity on this entire space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
open scoped TensorProduct
namespace CompactOccurrence

variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (P : SchrödingerPair S A)
variable (hπ : Genuine A.native.defining π) {χ : A.G →* ℂ}
  (hs : ∀ g, A.native.defining.data.rep g = 1 → g ≠ 1 → χ g = -1)
  [CompactSpace A.G] (a : CasselmanWallach P.source π) (hc : Continuous χ)

def testMap (π : A.G →* (E →L[ℂ] E)) (χ : A.G →* ℂ) :
    E ⊗[ℂ] Module.Dual ℂ E →ₗ[ℂ] (A.G → ℂ) :=
  TensorProduct.lift {
    toFun x := {
      toFun L g := χ g * L (π g x)
      map_add' L M := funext fun g ↦ mul_add _ _ _
      map_smul' c L := funext fun g ↦ mul_left_comm _ _ _ }
    map_add' x y := by
      ext L g
      simp only [map_add,mul_add,LinearMap.coe_mk,AddHom.coe_mk,
        LinearMap.add_apply,Pi.add_apply]
    map_smul' c x := by
      ext L g
      simp only [map_smul,smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk,
        RingHom.id_apply,LinearMap.smul_apply,Pi.smul_apply,mul_left_comm] }

omit [CompactSpace A.G] in
theorem testMap_pure (x : E) (L : Module.Dual ℂ E) (g : A.G) :
    testMap π χ (x ⊗ₜ[ℂ] L) g = χ g * L (π g x) := rfl

include a hπ hc hs

theorem testMap_range (f) (hf : f ∈ LinearMap.range (testMap π χ)) :
    Continuous f ∧ Function.FactorsThrough f (entries A) := by
  have := a.poly
  have := a.separated
  have := a.compact_finite
  obtain ⟨w,rfl⟩ := hf
  induction w using TensorProduct.inductionOn with
  | tmul x L =>
    let M : E →L[ℂ] ℂ := ⟨L,L.continuous_of_finiteDimensional⟩
    exact ⟨hc.mul (M.continuous.comp (a.strong x)),factors P hπ hs x M⟩
  | add x y h g =>
    rw [map_add]
    exact ⟨h.1.add g.1,fun _ _ e ↦ congrArg₂ (· + ·) (h.2 e) (g.2 e)⟩

theorem identity_moment (μ : Measure A.G) [μ.IsHaarMeasure] :
    ∃ p : Pol (Module.Dual ℂ (Module.End ℂ A.V)), ∀ (x : E) (L : E →L[ℂ] ℂ),
      (∫ g, eval (entries A g) p * (χ g * L (π g x)) ∂μ) = L x := by
  have := a.compact_finite
  let W := LinearMap.range (testMap π χ)
  have H := testMap_range P hπ hs a hc
  let l : Module.Dual ℂ W := (LinearMap.proj 1).comp W.subtype
  obtain ⟨p,hp⟩ := PolynomialImage.kernel (entries A) (PolynomialImage.conjugateCoord A.space)
    (entries_conj A) μ (continuous_entries A) W
    (fun f hf ↦ (H f hf).1) (fun f hf ↦ (H f hf).2) l
  refine ⟨p,fun x L ↦ ?_⟩
  let f := (testMap π χ).rangeRestrict (x ⊗ₜ[ℂ] L.toLinearMap)
  have he : l f = L x := by
    change χ 1 * L (π 1 x) = _
    rw [map_one,map_one,one_mul,one_apply_eq_self]
  exact (hp f).symm.trans he

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
