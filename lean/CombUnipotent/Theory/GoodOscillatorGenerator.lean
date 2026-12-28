import CombUnipotent.Theory.GoodOscillatorMean

/-! # The infinitesimal implementer with its actual scalar phase -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)
variable [FiniteDimensional ℂ E] (d : ℂ)

/-- The scalar is fixed by the implementer, without any normalization of
the character of its one-parameter subgroup. -/
def generator : Module.End ℂ (Model l) :=
  quad D P.Z + (d - center P) • (1 : Module.End ℂ (Model l))

theorem generator_apply (u : Model l) :
    generator P d u = quad D P.Z u + (d - center P) • u := rfl

theorem generator_cont : Continuous (generator P d) := by
  simp only [show ⇑(generator P d) = _ from funext (generator_apply P d)]
  exact (quad_continuous D P.Z).add (continuous_id.const_smul (d - center P))

def Derives (u : Model l) : Prop :=
  ∀ v : Model l, HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op u) v)
    (Heisenberg.pairing (generator P d u) v) 0

theorem translate (hd : C.d = -1) (hs : C.ε = -1)
    (x : E) (u : Model l) (hu : Derives P d u) : Derives P d (op D x u) := by
  intro v
  have hv := P.variation x u (pairCLM v)
  simp only [pairCLM_apply] at hv
  have he (w : Model l) : Heisenberg.pairing (op D x w) v =
      -Heisenberg.pairing w (op D (C.J x) v) := by
    rw [adjoint,C.J_sq,hs,hd,neg_one_mul,neg_neg,neg_neg,one_smul]
  have hk := (hu (op D (C.J x) v)).neg.add hv
  simp only [Pi.add_def,Pi.neg_def,← he] at hk
  have hh : generator P d (op D x u) = op D x (generator P d u) + op D (P.Z x) u := by
    rw [generator_apply,generator_apply,map_add,map_smul,
      eq_add_of_sub_eq (quad_bracket D hd hs P.lie x u),add_comm (op D (P.Z x) u),
      add_right_comm]
  rw [hh]
  simp only [P.shift,pairing_wave,map_add,inner_add_right]
  simpa only [pairing_wave] using hk

open Analysis.SectionTen.Moment
variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
    {A : ClassicalSpace W} {B : ClassicalSpace V} {hd : A.IsHoweDual B}
    {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    {F : Adapted (A.howeSpace B hd) l}
    (R : Fock.Oscillator A B β) (hi : LinearMap.ker β = ⊥)
    (ho : LinearMap.range β = A.polarization B) (T : Line F)

include R hi ho in
theorem on_vacuum (hh : ∀ t, Diagonal (T.move t)) (hd : HasDerivAt T.scalar d 0) :
    Derives T d (Vacuum.vector l) := by
  intro v
  have h := (projected R hi ho T hh v).add (hd.mul_const (Heisenberg.pairing (Vacuum.vector l) v))
  simp only [generator_apply,projection,residual,pairing_wave,map_sub,map_add,map_smul,
    inner_sub_right,inner_add_right,inner_smul_right,Pi.add_def,sub_add_cancel] at h ⊢
  rw [sub_mul,← add_sub_assoc,← sub_add_eq_add_sub]
  exact h

include R hi ho in
theorem dense (hh : ∀ t, Diagonal (T.move t)) (hd' : HasDerivAt T.scalar d 0) :
    Dense {u | Derives T d u} := by
  obtain ⟨φ,_,hφd,h1,hφ⟩ := embedding F R hi ho
  refine Dense.mono ?_ hφd
  rintro _ ⟨p,rfl⟩
  change Derives T d (φ p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : Pol ι) = c • (1 : Pol ι)
      by rw [← MvPolynomial.C_mul',mul_one],map_smul,h1]
    intro v
    simpa only [pairing_wave,map_smul,inner_smul_right] using
      (on_vacuum d R hi ho T hh hd' v).const_mul c
  | add p q hp hq =>
    rw [map_add]
    intro v
    simpa only [pairing_wave,map_add,inner_add_right,Pi.add_def] using (hp v).add (hq v)
  | mul_X p i hp =>
    obtain ⟨y,_,h⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z) hd hi i
    rw [← h,hφ]
    exact translate T d rfl rfl _ _ hp

end BMSZ.Theory.GoodOscillator
