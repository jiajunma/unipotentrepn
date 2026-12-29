import CombUnipotent.Howe.PolarCoefficient

/-!
# Joint vacuum coefficients on the actual dual pair

Each compact factor contributes exactly its vacuum character.
The remaining factor is strictly positive in every dimension.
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

variable {S A : ClassicalGroup} (Q : SchrödingerPair S A)

theorem source_phase (k : A.native.K) :
    Q.ω.vacuum (1,k.val) = Q.sourceCharacter k := by
  rw [Oscillator.vacuum_eq,Q.character_action,pairing_wave,map_smul,inner_smul_right,
    ← pairing_wave,Heisenberg.unit,mul_one]

theorem target_phase (k : S.native.K) :
    Q.ω.vacuum (k.val,1) = Q.targetCharacter k := by
  rw [Oscillator.vacuum_eq,Q.target_character_action,pairing_wave,map_smul,inner_smul_right,
    ← pairing_wave,Heisenberg.unit,mul_one]

theorem polar_vacuum (u : S.native.K) (v : A.native.K)
    {x : S.G} {y : A.G} (hx : AxisFactor S.native.defining x)
    (hy : AxisFactor A.native.defining y) :
    ∃ r : ℝ, 0 < r ∧ Q.ω.vacuum (u.val * (x*x),v.val * (y*y)) =
      (Q.targetCharacter u * Q.sourceCharacter v) * (r : ℂ) := by
  obtain ⟨r,hr,h⟩ := positive_square Q.model Q.normalized hx hy
  have hu : Rotates Q.ω (u.val,1)⁻¹ :=
    rotates Q.normalized (S.native.K.inv_mem u.prop) (A.native.K.inv_mem A.native.K.one_mem)
  have hv : Rotates Q.ω (1,v.val)⁻¹ :=
    rotates Q.normalized (S.native.K.inv_mem S.native.K.one_mem) (A.native.K.inv_mem v.prop)
  refine ⟨r,hr,?_⟩
  rw [show (u.val * (x*x),v.val * (y*y)) =
    (u.val,1) * ((1,v.val) * (x*x,y*y)) by simp,hu.left,hv.left,h,source_phase,
    target_phase,mul_assoc]

theorem polar_product {χ : A.native.K → ℂ} {f : A.G → ℂ} (h : PolarPositive A χ f)
    (hm : MatchesVacuum Q χ) (u : S.native.K) {x : S.G} (hx : AxisFactor S.native.defining x)
    (g : A.G) :
    ∃ r : ℝ, 0 < r ∧ f g * Q.ω.vacuum (u.val * (x*x),g) = Q.targetCharacter u * (r : ℂ) := by
  obtain ⟨v,hv,y,rfl,hy⟩ := axis_factor Q.source.standard g
  obtain ⟨a,ha,ea⟩ := h ⟨v,hv⟩ y hy
  obtain ⟨b,hb,eb⟩ := polar_vacuum Q u ⟨v,hv⟩ hx hy
  refine ⟨a*b,mul_pos ha hb,?_⟩
  rw [ea,eb,Complex.ofReal_mul]
  calc
    _ = (χ ⟨v,hv⟩ * Q.sourceCharacter ⟨v,hv⟩) *
        (Q.targetCharacter u * ((a : ℂ) * (b : ℂ))) := by ring
    _ = _ := by rw [hm,one_mul]

end BMSZ.Howe.SmoothTower
