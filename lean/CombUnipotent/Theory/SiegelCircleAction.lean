import CombUnipotent.Theory.SiegelCircleGrades

/-! # Compact covariance on all creation operators -/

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

variable [FiniteDimensional ℂ W] (hd : P.IsHoweDual Q)
  (hp : P.d = -1) (hs : Definite Q b) {g : P.realGroup}
  (hg : Scalar P g (angle b z)) (hz : conj z * z = 1)

include hd hp hs hg hz

theorem acts_inverse {w} (hw : w ∈ P.creation Q) (x : V) :
    w x = z • w (g.val x) := by
  obtain ⟨a,c,rfl⟩ := grade_decomposition P hp x
  rw [map_add,map_add g.val,hg a,conjugate hg c,map_add,map_smul,map_smul]
  have he : z * conj z = 1 := by rwa [mul_comm]
  cases b
  · have h : w (P.J c) = 0 := negative_zero hd hs hw ⟨_,Fock.mem_N.mpr (conjugate_eigen P hp c)⟩
    simp [h,angle,smul_smul,he]
  · simp [positive_zero hd hs hw a,angle,smul_smul,he]

variable [FiniteDimensional ℂ V]

theorem pair_creation {w} (hw : w ∈ P.creation Q) :
    (pair hd g 1).val w = z • w := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := g.val.surjective x
  change w (g.val.symm (g.val y)) = z • w (g.val y)
  rw [LinearEquiv.symm_apply_apply]
  exact acts_inverse hd hp hs hg hz hw y

variable {l : ℕ} (D : Adapted (P.howeSpace Q hd) l) (T : Implementer l)

theorem covariance (hi : ∀ x s, T.sym (Symplectic.point x s) =
      Symplectic.point (D.act (pair hd g 1) x) s)
    (hv : T.op (Vacuum.vector l) = z^2 • Vacuum.vector l) : Acts D T z := by
  refine ⟨hv,fun w hw x ↦ ?_⟩
  have he := Moment.Fock.Schrodinger.covariance D (pair hd g 1) T hi w
  rw [pair_creation hd hp hs hg hz hw,map_smul] at he
  exact LinearMap.congr_fun he x

omit hd hp hs hg in
theorem signed_angle (b : Bool) :
    (angle b z ^ 2) ^ SiegelRankOne.sign b = z ^ 2 := by
  cases b
  · have he : conj z ≠ 0 := fun e ↦ by simp [e] at hz
    have hh : (conj z)⁻¹ = z := inv_eq_of_mul_eq_one_right hz
    simp [angle,SiegelRankOne.sign,← inv_pow,hh]
  · simp [angle,SiegelRankOne.sign]

end BMSZ.Theory.SiegelCircle
