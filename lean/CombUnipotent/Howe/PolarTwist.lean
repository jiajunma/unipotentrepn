import CombUnipotent.Howe.PolarIntegral
import CombUnipotent.Howe.SourceDuality
import CombUnipotent.Howe.StepTwist

/-!
# Changes of model and characters for positive polar coefficients

A character is trivial on every positive square since the half factor is
conjugate to its inverse. Isomorphisms act on the second argument through
the smooth transpose.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate


variable {A : ClassicalGroup} {d : A.CoverData} {X Z : Theory.Action A.G}
  {χ : A.native.K → ℂ}

theorem axis_character (τ : A.G →* ℂ) {t : A.G} (ht : AxisFactor A.native.defining t) :
    τ (t*t) = 1 := by
  obtain ⟨u,_,hu⟩ := ht.2.2
  have e : τ t⁻¹ = τ t := by
    rw [← hu,map_mul,map_mul,mul_comm (τ u),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  calc
    τ (t*t) = τ t * τ t⁻¹ := by rw [map_mul,e]
    _ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]

theorem HasPolar.twist (τ : UnitaryCharacter A.G) (h : HasPolar d X χ) :
    HasPolar d (GoodTower.twist τ.val X) (fun k ↦ τ.val k.val * χ k) := by
  obtain ⟨Y,J,b,x,y,h⟩ := h
  refine ⟨GoodTower.twist τ.inverse.val Y,J,b.twist τ,x,y,?_⟩
  intro k t ht
  obtain ⟨r,hr,e⟩ := h k t ht
  dsimp only at e
  refine ⟨r,hr,?_⟩
  change J (τ.val (k.val * (t*t)) • X.act (k.val * (t*t)) x) y = _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,e,map_mul,axis_character τ.val ht,
    mul_one,mul_assoc]

theorem HasPolar.pull (m : Theory.Action.Match X Z) (h : HasPolar d Z χ) :
    HasPolar d X χ := by
  obtain ⟨Y,J,b,z,y,h⟩ := h
  obtain ⟨x,rfl⟩ := m.onto z
  have q : CasselmanWallach d (operators X) :=
    b.left.transport (equivalence (TypeAPacket.inverse m)) (intertwines _)
  refine ⟨_,_,q.dual_pairing,x,q.dual_pairing.transpose b m.f m.intertwines y,?_⟩
  simp only [q.dual_pairing.transpose_pair b m.f m.intertwines,
    show ∀ g x, m.f (X.act g x) = Z.act g (m.f x) from m.intertwines]
  exact h

theorem HasPolar.transport (m : Theory.Action.Match X Z) (h : HasPolar d X χ) :
    HasPolar d Z χ :=
  h.pull (TypeAPacket.inverse m)

theorem line_polar (d : A.CoverData) (τ : UnitaryCharacter A.G) :
    HasPolar d (GLUnitary.line τ.val) (fun k ↦ τ.val k.val) := by
  have b := (line_cw d τ).dual_pairing
  let J : Pairing ℂ (line_cw d τ).smoothDual.V := (line_cw d τ).dualEvaluation
  have ne : ∃ y, J (1 : ℂ) y ≠ 0 := by
    by_contra! h
    exact one_ne_zero (α := ℂ) (b.pairing.left _ h)
  obtain ⟨y,hy⟩ := ne
  refine ⟨_,J,b,(1 : ℂ),(J (1 : ℂ) y)⁻¹ • y,?_⟩
  intro k t ht
  refine ⟨1,one_pos,?_⟩
  change J (τ.val (k.val * (t*t)) • (1 : ℂ)) _ = _
  rw [map_smul J,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hy,
    map_mul,axis_character τ.val ht,mul_one,Complex.ofReal_one]

end BMSZ.Howe.SmoothTower
