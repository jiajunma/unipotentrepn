import CombUnipotent.Theory.SiegelComponentSplit

/-! # The grading involution on the split orthogonal target -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open ClassicalSpace
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem restricted (T : Module.End ℂ V) (a : ℂ) :
    ∃ h : ∀ v ∈ T.eigenspace a, T v ∈ T.eigenspace a,
      LinearMap.det (T.restrict h) = a ^ finrank ℂ (T.eigenspace a) := by
  have h : ∀ v ∈ T.eigenspace a, T v ∈ T.eigenspace a := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff.mp hv]
    exact Submodule.smul_mem _ _ hv
  have he : T.restrict h = a • LinearMap.id := by
    ext v
    exact Module.End.mem_eigenspace_iff.mp v.prop
  exact ⟨h,by rw [he,LinearMap.det_smul,LinearMap.det_id,mul_one]⟩

theorem inverter_det (C : ClassicalSpace V) (hd : C.d = 1) :
    Fock.full C.inverter = (-1:ℂ) ^ C.gradingSignature.2 := by
  have he : C.S = C.L := by
    rw [ClassicalSpace.S,hd,ClassicalSpace.phase,ite_eq_left rfl,inv_one,one_smul]
  obtain ⟨hp,h₁⟩ := restricted C.S 1
  obtain ⟨hm,h₂⟩ := restricted C.S (-1)
  change LinearMap.det C.L = _
  rw [← he,LinearMap.det_eq_det_restrict_mul_of_isCompl C.grading_isCompl hp hm,h₁,h₂,
    one_pow,one_mul]
  rfl

variable {R : ClassicalGroup}

def grading (R : ClassicalGroup) : R.native.K := by
  refine ⟨SiegelSeed.lift R.space.inverter,?_⟩
  change (rep R _).val ∈ R.space.compactGroup
  rw [projects]
  exact R.space.inverter_compact

theorem represented (R : ClassicalGroup) : rep R (grading R).val = R.space.inverter :=
  projects _

theorem linear (hd : R.space.d = 1) : R.sig.kind ≠ .M := by
  intro e
  rw [R.native.matched.d,Analysis.Polar.Lie.grading,e] at hd
  norm_num at hd

theorem square (c : R.CoverData) (hd : R.space.d = 1) : grading R * grading R = 1 := by
  apply Subtype.ext
  apply c.standard.faithful (linear hd)
  change rep R ((grading R).val * (grading R).val) = rep R 1
  rw [map_mul,represented,map_one]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change R.space.L (R.space.L x) = x
  rw [R.space.L_sq,hd,one_smul]

theorem central (c : R.CoverData) (hd : R.space.d = 1) (a : R.native.K) :
    grading R * a = a * grading R := by
  apply Subtype.ext
  apply c.standard.faithful (linear hd)
  change rep R ((grading R).val * a.val) = rep R (a.val * (grading R).val)
  rw [map_mul,map_mul,represented]
  apply Subtype.ext
  apply LinearEquiv.ext
  exact a.prop.2

end BMSZ.Theory.SiegelComponent
