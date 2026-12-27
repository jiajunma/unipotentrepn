import CombUnipotent.Analysis.IntegralFockVacuumLine

/-! # A dense domain for the infinitesimal formula from a single vacuum test -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

theorem derives_smul (u : Model l) (hu : P.Derives u) (c : ℂ) : P.Derives (c • u) := by
  intro v
  simpa only [pairing_wave,map_smul,inner_smul_right] using (hu v).const_mul c

theorem derives_add (u v : Model l) (hu : P.Derives u) (hv : P.Derives v) :
    P.Derives (u+v) := by
  intro z
  simpa only [pairing_wave,map_add,inner_add_right,Pi.add_def] using (hu z).add (hv z)


variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {P₁ : ClassicalSpace W} {Q₁ : ClassicalSpace V} {hd : P₁.IsHoweDual Q₁}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {B : Adapted (P₁.howeSpace Q₁ hd) l}
  (R : Fock.Oscillator P₁ Q₁ β)
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P₁.polarization Q₁)
  {A : Line B}

include R hi ho in
theorem derives_vacuum (ha : A.Normalized) : A.Derives (Vacuum.vector l) := by
  obtain ⟨φ,_,hφd,h1,hφ⟩ := embedding B R hi ho
  obtain ⟨M,hM,hb⟩ := slope_bounded ha
  intro v
  apply (A.slope_iff v).mpr
  refine weak_closure hM hb hφd ?_ v
  rintro _ ⟨p,rfl⟩
  apply (A.slope_iff _).mp
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : Pol ι) = c • (1 : Pol ι)
      by rw [← MvPolynomial.C_mul',mul_one],map_smul,h1]
    simpa only [pairing_wave,map_smul,inner_smul_left] using
      ha.first.const_mul ((starRingEnd ℂ) c)
  | add p q hp hq =>
    simpa only [pairing_wave,map_add,inner_add_left,Pi.add_def] using hp.add hq
  | mul_X p i _ =>
    obtain ⟨y,hy,h⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z) hd hi i
    rw [← h,hφ]
    apply A.dual_vacuum rfl rfl
    apply kills
    let C := P₁.howeSpace Q₁ hd
    have he : C.L y = I • y := (P₁.mem_creation_iff_eigen Q₁ y).mp hy
    change C.L (C.J y) = _
    rw [← C.comm,he,map_smulₛₗ,Complex.conj_I]

include R hi ho in
theorem dense_derives (ha : A.Normalized) : Dense {u | A.Derives u} := by
  obtain ⟨φ,_,hφd,h1,hφ⟩ := embedding B R hi ho
  refine Dense.mono ?_ hφd
  rintro _ ⟨p,rfl⟩
  change A.Derives (φ p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : Pol ι) = c • (1 : Pol ι)
      by rw [← MvPolynomial.C_mul',mul_one],map_smul,h1]
    exact A.derives_smul _ (derives_vacuum R hi ho ha) _
  | add p q hp hq => rw [map_add]; exact A.derives_add _ _ hp hq
  | mul_X p i hp =>
    obtain ⟨y,_,h⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z) hd hi i
    rw [← h,hφ]
    exact A.translate rfl rfl _ _ hp

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
