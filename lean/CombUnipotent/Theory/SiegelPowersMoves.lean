import CombUnipotent.Theory.SiegelPowersKernel

/-! # The two circle weights on an arbitrary creation direction -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle
open Analysis.Polar.Conjugacy Inactive

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] (hd : P.IsHoweDual Q) (hp : P.d = -1)
  {w : V →ₗ[ℂ] W} (hw : w ∈ P.creation Q)

def part (P : ClassicalSpace V) (w : V →ₗ[ℂ] W) (y : V) : V →ₗ[ℂ] W :=
  w.comp (line P y y)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem affine (y r : V) (z : ℂ) :
    w (phaseLine P y z r) = (w - part P w y + z • part P w y) r := by
  simp only [phaseLine_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,part,LinearMap.comp_apply,line_apply,smul_smul,sub_mul,one_mul,
    sub_smul,map_sub]
  abel

include hd hp hw
theorem moves (b : Bool)
    (h : (if b then Q.gradingSignature.1 else Q.gradingSignature.2) < P.gradingSignature.1) :
    ∃ u v : V →ₗ[ℂ] W, ∀ z : ℂ, conj z * z = 1 →
      ∃ g : P.realGroup, g.val ∈ P.compactGroup ∧
      angle b (LinearMap.det (positive P g)) = z ∧ (pair hd g 1).val w = u + z • v := by
  cases b
  · obtain ⟨x,hx,he⟩ := second_grade hd hp hw h
    refine ⟨w - part P w x,part P w x,fun z hz ↦ ?_⟩
    obtain ⟨g,hg,hf,ha⟩ := turn hp x hx (angle_unit false hz)
    refine ⟨g,hg,by rw [hf];simp [angle],?_⟩
    apply LinearMap.ext
    intro r
    change w (g.val.symm r) = _
    rw [ha,phaseLine_apply,map_add,map_smul,he,smul_zero,add_zero]
    rw [show conj (angle false z) = z by simp [angle]]
    exact affine (P := P) x.val r z
  obtain ⟨x,hx,he⟩ := first_grade hd hw h
  refine ⟨w - part P w (P.J x),part P w (P.J x),fun z hz ↦ ?_⟩
  obtain ⟨g,hg,hf,ha⟩ := turn hp x hx hz
  refine ⟨g,hg,hf,?_⟩
  apply LinearMap.ext
  intro r
  change w (g.val.symm r) = _
  rw [ha,← phaseLine_comm (orthogonal hp x x),phaseLine_apply,map_add,map_smul,he,
    smul_zero,add_zero]
  exact affine _ _ _

end BMSZ.Theory.SiegelPowers
