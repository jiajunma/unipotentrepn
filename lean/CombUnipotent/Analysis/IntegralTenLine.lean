import CombUnipotent.Analysis.IntegralTenStage

/-! # A one-dimensional initial representation in every type -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial

variable {A : Stage} {X : Smooth A}

structure Line (X : Smooth A) where
  coord : X.E ≃L[ℂ] ℂ
  character : UnitaryCharacter A.G
  equivariant : ∀ g x, coord (X.π g x) = character.val g * coord x

namespace Line
variable (L : Line X)

def pair : Pairing X.E ℂ := (LinearMap.mul ℂ ℂ).comp L.coord.toLinearEquiv.toLinearMap

def dual (g : A.G) : ℂ →L[ℂ] ℂ := L.character.val g⁻¹ • ContinuousLinearMap.id ℂ ℂ

def conjugation : X.E →L⋆[ℂ] ℂ where
  toFun x := conj (L.coord x)
  map_add' x y := by simp
  map_smul' c x := by simp
  cont := Complex.continuous_conj.comp L.coord.continuous

theorem dense : DenseRange L.conjugation := by
  refine Function.Surjective.denseRange ?_
  intro z
  refine ⟨L.coord.symm (conj z),?_⟩
  change conj (L.coord (L.coord.symm (conj z))) = z
  simp

theorem paired : QuotientDual.Paired (fun g ↦ X.π g) L.dual L.pair where
  continuous := (L.coord.continuous.comp continuous_fst).mul continuous_snd
  left x hx := L.coord.injective (by simpa [pair] using hx 1)
  right y hy := by simpa [pair] using hy (L.coord.symm 1)
  adjoint g x y := by
    change L.coord x * (L.character.val g⁻¹ * y) = L.coord (X.π g⁻¹ x) * y
    rw [L.equivariant,mul_left_comm,mul_assoc]

theorem positive : UnitaryForm (fun g ↦ X.π g) (realize L.pair L.conjugation) where
  continuous := realize_continuous L.paired.continuous _
  hermitian x y := by
    change conj (L.coord x * conj (L.coord y)) = L.coord y * conj (L.coord x)
    simp [mul_comm]
  positive x hx := by
    have h : L.coord x ≠ 0 := fun e ↦ hx (L.coord.injective (e.trans (map_zero L.coord).symm))
    change 0 < (L.coord x * conj (L.coord x)).re
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr h) _
  invariant g x y := by
    change L.coord (X.π g y) * conj (L.coord (X.π g x)) = L.coord y * conj (L.coord x)
    rw [L.equivariant,L.equivariant,map_mul,mul_mul_mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,L.character.unit]
    simp

include L in
theorem nonzero : Nontrivial X.E := L.coord.symm.injective.nontrivial

include L in
theorem irreducible : Positive.Irreducible (fun g ↦ (X.π g).toLinearMap) := by
  intro M _ _
  by_cases h : M = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hc : L.coord x ≠ 0 :=
    fun e ↦ hne (L.coord.injective (e.trans (map_zero L.coord).symm))
  right
  rw [eq_top_iff]
  intro y _
  have he : (L.coord y / L.coord x) • x = y := by
    apply L.coord.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hc]
  exact he ▸ M.smul_mem (L.coord y / L.coord x) hx

end Line

end InductionStep

end BMSZ.Analysis.SectionTen
