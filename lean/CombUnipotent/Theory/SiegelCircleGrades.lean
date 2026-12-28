import CombUnipotent.Theory.SiegelCircleFixed

/-! # The quaternionic definiteness condition and the active compact grade -/

noncomputable section

namespace BMSZ.Theory.SiegelCircle
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {b : Bool} {z : ℂ}

/-- The Boolean is true when the positive grade on the source vanishes. -/
def Definite (Q : ClassicalSpace W) (b : Bool) :=
  if b then Q.gradingSignature.1 = 0 else Q.gradingSignature.2 = 0

theorem intertwines (hd : P.IsHoweDual Q) {w} (hw : w ∈ P.creation Q) (x : V) :
    Q.S (w x) = w (P.S x) := by
  have h := LinearMap.congr_fun ((P.mem_creation_iff_eigen Q _).mp hw) (P.S x)
  rw [P.homL_apply_grading Q hd,P.S_sq,LinearMap.smul_apply] at h
  exact smul_right_injective _ Complex.I_ne_zero h

section
variable [FiniteDimensional ℂ W]

theorem positive_zero (hd : P.IsHoweDual Q) (h : Definite Q true)
    {w} (hw : w ∈ P.creation Q) (x : Fock.P P) : w x = 0 := by
  have he : w x ∈ Fock.P Q := Fock.mem_P.mpr (by rw [intertwines hd hw,grade_eigen])
  have hr : finrank ℂ (Fock.P Q) = 0 := h
  rw [Submodule.finrank_eq_zero.mp hr] at he
  exact he

theorem negative_zero (hd : P.IsHoweDual Q) (h : Definite Q false)
    {w} (hw : w ∈ P.creation Q) (x : Fock.N P) : w x = 0 := by
  have he : w x ∈ Fock.N Q :=
    Fock.mem_N.mpr (by rw [intertwines hd hw,Fock.mem_N.mp x.prop,map_neg])
  have hr : finrank ℂ (Fock.N Q) = 0 := h
  rw [Submodule.finrank_eq_zero.mp hr] at he
  exact he

end

/-- Choose the orientation so that the creation character is $z$. -/
def angle (b : Bool) (z : ℂ) : ℂ := if b then z else conj z

theorem angle_unit (b : Bool) (hz : conj z * z = 1) :
    conj (angle b z) * angle b z = 1 := by
  cases b
  · simpa [angle,mul_comm] using hz
  · exact hz

def Scalar (P : ClassicalSpace V) (g : P.realGroup) (c : ℂ) :=
  ∀ x : Fock.P P, g.val x = c • x.val

theorem conjugate {g : P.realGroup} (hg : Scalar P g z)
    (x : Fock.P P) : g.val (P.J x) = conj z • P.J x := by
  rw [← g.prop.2,hg x,map_smulₛₗ]

section
variable [FiniteDimensional ℂ V] (hp : P.d = -1)

include hp in
theorem rotation (hz : conj z * z = 1) :
    ∃ g : P.realGroup, g.val ∈ P.compactGroup ∧ Scalar P g z := by
  obtain ⟨e,he,hm⟩ := Moment.Fock.rotate P (Fock.P P)
    (fun x h ↦ by rw [P.L_eq_phase_S,Fock.mem_P.mp h]; exact Submodule.smul_mem _ _ h)
    (fun x hx y hy ↦ isotropic_plus P hp x y (Fock.mem_P.mp hx) (Fock.mem_P.mp hy)) z hz
  exact ⟨⟨e,he.1⟩,he,fun x ↦ hm _ x.prop⟩

theorem determinant {g : P.realGroup} (hk : g.val ∈ P.compactGroup)
    (hg : Scalar P g z) :
    LinearMap.det (positive P g) = z ^ P.gradingSignature.1 := by
  have hu : Fock.posK g hk = z • (LinearMap.id : End ℂ (Fock.P P)) :=
    LinearMap.ext fun x ↦ Subtype.ext (hg x)
  rw [← Fock.posK_det g hk,hu,LinearMap.det_smul,LinearMap.det_id,mul_one]
  rfl

end

end BMSZ.Theory.SiegelCircle
