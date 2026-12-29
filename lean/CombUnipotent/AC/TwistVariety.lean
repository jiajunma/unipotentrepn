import CombUnipotent.AC.TwistSymbols
import CombUnipotent.AC.TranslateUnion

/-! # PBW varieties transform by pullback on the actual skew dual -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen.InductionStep


theorem dual_inv (g : Q.isometryGroup) (l : Module.Dual ℂ (matrixLie Q)) :
    dual g (dual g⁻¹ l) = l := by
  apply LinearMap.ext
  intro x
  change l (adjoint g⁻¹ (adjoint g x)) = l x
  rw [← adjoint_mul,inv_mul_cancel,adjoint_one]

theorem translate_inv (g : Q.isometryGroup) (J : TwoSidedIdeal (algebra Q)) :
    translate g⁻¹ (translate g J) = J := by
  ext u
  rw [mem_translate,mem_translate,← twist_mul,mul_inv_cancel,twist_one]

variable [FiniteDimensional ℂ V]

theorem variety_pull (g : Q.isometryGroup) (J : TwoSidedIdeal (algebra Q))
    {ξ : Module.Dual ℂ (matrixLie Q)} (hx : ξ ∈ (AV.enveloping (matrixLie Q)).variety J) :
    dual g ξ ∈ (AV.enveloping (matrixLie Q)).variety (translate g J) := by
  obtain ⟨l,rfl,h⟩ := hx
  refine ⟨l.comp (first g),?_,fun p hp ↦ ?_⟩
  · apply LinearMap.ext
    intro x
    exact congrArg l (first_gen g x)
  have he := h _ (renames_equations g J hp)
  rw [MvPolynomial.eval_rename] at he
  have eq : (⇑(l.comp (coordinates (pbw Q)).choose)) ∘ rename g =
      ⇑((l.comp (first g)).comp (coordinates (pbw Q)).choose) :=
    funext fun i ↦ congrArg l (choose_rename g i)
  rw [eq] at he
  exact he

theorem variety_translate (g : Q.isometryGroup) (J : TwoSidedIdeal (algebra Q)) :
    (AV.enveloping (matrixLie Q)).variety (translate g J) =
      dual g '' (AV.enveloping (matrixLie Q)).variety J := by
  apply Set.Subset.antisymm
  · intro ξ h
    have he := variety_pull g⁻¹ _ h
    rw [translate_inv] at he
    exact ⟨_,he,dual_inv g ξ⟩
  rintro _ ⟨_,h,rfl⟩
  exact variety_pull g J h

theorem quotient_varieties (s : Cover G Q) (h : FiniteConjugates Q) :
    QuotientVarieties s := by
  intro X _ _ M hi
  refine ⟨hi.simple_image,fun e ↦ ⟨finite_translates h s _,HC.ann_translates e hi,?_⟩⟩
  rw [variety_union h hi e]
  exact congrArg Set.iUnion (funext fun k ↦ variety_translate _ _)

end BMSZ.AC.Isometry
