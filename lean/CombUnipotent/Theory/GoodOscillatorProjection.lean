import CombUnipotent.Theory.GoodOscillatorResidual

/-! # Weak differentiability orthogonal to the Gaussian line -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)
variable [FiniteDimensional ℂ E]

def center (P : Line D) : ℂ :=
  Heisenberg.pairing (quad D P.Z (Vacuum.vector l)) (Vacuum.vector l)

def projection (P : Line D) : Model l :=
  quad D P.Z (Vacuum.vector l) - center P • Vacuum.vector l

theorem perpendicular (v : Model l) (hv : Heisenberg.pairing (Vacuum.vector l) v = 0)
    (h : HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) v)
      (Heisenberg.pairing (quad D P.Z (Vacuum.vector l)) v) 0) :
    HasDerivAt (fun t ↦ Heisenberg.pairing (residual P t) v)
      (Heisenberg.pairing (projection P) v) 0 := by
  simp only [pairing_wave] at hv h
  simpa only [residual,projection,pairing_wave,map_sub,map_smul,inner_sub_right,
    inner_smul_right,hv,mul_zero,sub_zero] using h

theorem vac :
    HasDerivAt (fun t ↦ Heisenberg.pairing (residual P t) (Vacuum.vector l))
      (Heisenberg.pairing (projection P) (Vacuum.vector l)) 0 := by
  have hu := Heisenberg.unit l
  simp only [pairing_wave] at hu
  simp only [residual,projection,center,Line.scalar,pairing_wave,map_sub,map_smul,
    inner_sub_right,inner_smul_right,hu,mul_one,sub_self]
  exact hasDerivAt_const _ _

open Analysis.SectionTen.Moment
variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
    {A : ClassicalSpace W} {B : ClassicalSpace V} {hd : A.IsHoweDual B}
    {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    {F : Adapted (A.howeSpace B hd) l}
    (R : Fock.Oscillator A B β) (hi : LinearMap.ker β = ⊥)
    (ho : LinearMap.range β = A.polarization B) (T : Line F)

include R hi ho in
theorem projected (hh : ∀ t, Diagonal (T.move t)) (v : Model l) :
    HasDerivAt (fun t ↦ Heisenberg.pairing (residual T t) v)
      (Heisenberg.pairing (projection T) v) 0 := by
  obtain ⟨φ,_,hφd,h1,hφ⟩ := embedding F R hi ho
  obtain ⟨M,hM,hb⟩ := bounded T hh
  apply (derivative_iff T _ _).mpr
  refine Line.weak_closure hM hb hφd ?_ v
  rintro _ ⟨p,rfl⟩
  apply (derivative_iff T _ _).mp
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : Pol ι) = c • (1 : Pol ι)
      by rw [← MvPolynomial.C_mul',mul_one],map_smul,h1]
    simpa only [pairing_wave,map_smul,inner_smul_left] using
      (vac T).const_mul ((starRingEnd ℂ) c)
  | add p q hp hq =>
    simpa only [pairing_wave,map_add,inner_add_left,Pi.add_def] using hp.add hq
  | mul_X p i _ =>
    obtain ⟨y,hy,h⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z) hd hi i
    rw [← h,hφ]
    have hk : op F ((A.howeSpace B hd).J y) (Vacuum.vector l) = 0 := by
      apply kills
      let C := A.howeSpace B hd
      have he : C.L y = Complex.I • y := (A.mem_creation_iff_eigen B y).mp hy
      change C.L (C.J y) = _
      rw [← C.comm,he,map_smulₛₗ,Complex.conj_I]
    apply perpendicular T _ _ (T.dual_vacuum rfl rfl hk _)
    rw [adjoint,hk,pairing_wave,map_zero,inner_zero_right,neg_zero]

end BMSZ.Theory.GoodOscillator
