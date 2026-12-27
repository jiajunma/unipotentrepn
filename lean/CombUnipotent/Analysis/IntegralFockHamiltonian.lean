import CombUnipotent.Analysis.IntegralFockNormal
import CombUnipotent.Classical.Trace
import CombUnipotent.Analysis.IntegralFockNull

/-! # The trace identification and the Hamiltonian of a Howe direction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical TensorProduct

variable {ι : Type*}

open BMSZ.ClassicalSpace
open Complex (I)
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

def lie (X : Module.End ℂ W) (Y : Module.End ℂ V) : Module.End ℂ (W →ₗ[ℂ] V) :=
  LinearMap.llcomp ℂ W V V Y - (LinearMap.llcomp ℂ W W V).flip X

theorem lie_apply (X : Module.End ℂ W) (Y : Module.End ℂ V) (f : W →ₗ[ℂ] V) :
    lie X Y f = Y.comp f - f.comp X := rfl

theorem lie_grade {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.p) (hy : Y ∈ Q.p) (f : W →ₗ[ℂ] V) :
    P.homL Q (lie X Y f) = -lie X Y (P.homL Q f) := by
  ext x
  simp only [lie_apply,homL_apply,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply]
  rw [P.L_eq_phase_S,P.L_eq_phase_S,Q.L_eq_phase_S,Q.L_eq_phase_S,Q.L_eq_phase_S]
  simp only [map_smul,map_sub,hx.2,hy.2,map_neg,smul_neg,smul_sub]
  abel

variable [FiniteDimensional ℂ W]

def pairing (P : ClassicalSpace W) : LinearMap.BilinForm ℂ P.p :=
  LinearMap.mk₂ ℂ (fun A B ↦ LinearMap.trace ℂ W (A.val * B.val))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

theorem pairing_nondegenerate (P : ClassicalSpace W) : (pairing P).Nondegenerate := by
  have hr (A : P.p) (h : ∀ B, pairing P B A = 0) : A = 0 := by
    obtain ⟨ha,ht⟩ := P.mem_p.mp A.prop
    have hs : P.theta (P.sigma A.val) = - P.sigma A.val := by
      rw [← P.sigma_theta,ht,← neg_one_smul ℂ A.val,P.sigma_smul,map_neg,map_one,neg_one_smul]
    have hm := P.p.neg_mem (P.mem_p.mpr ⟨P.sigma_mem_g ha,hs⟩)
    apply Subtype.ext
    change A.val = 0
    by_contra hn
    have hneg := P.trace_cartan_neg ha hn
    rw [hs,show LinearMap.trace ℂ W (- P.sigma A.val * A.val) = 0 from h ⟨_,hm⟩,
      Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  refine ⟨fun A h ↦ hr A fun B ↦ ?_,hr⟩
  change LinearMap.trace ℂ W (B.val.comp A.val) = 0
  rw [LinearMap.trace_comp_comm']
  exact h B

def traceDirection (P : ClassicalSpace W) (u : Coordinate W) : P.p :=
  ((pairing P).toDual (pairing_nondegenerate P)).symm (u.comp P.p.subtype)

theorem trace_direction (P : ClassicalSpace W) (u : Coordinate W) {e : Module.End ℂ W} (he : e ∈ P.p) :
    LinearMap.trace ℂ W ((traceDirection P u).val.comp e) = u e :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := pairing P) (hB := pairing_nondegenerate P)
    (u.comp P.p.subtype) ⟨e,he⟩

variable [FiniteDimensional ℂ V]

theorem hamiltonian (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (X : Module.End ℂ W) (Y : Module.End ℂ V) (f : W →ₗ[ℂ] V) :
    P.homB Q f (lie X Y f) = P.d *
      (LinearMap.trace ℂ V (Y.comp (P.momentRight Q f)) -
       LinearMap.trace ℂ W (X.comp (P.momentLeft Q f))) := by
  rw [homB_apply,lie_apply,LinearMap.comp_sub,map_sub]
  congr 2
  · rw [LinearMap.trace_comp_comm']
    rfl
  · change LinearMap.trace ℂ W ((P.momentLeft Q f).comp X) = _
    rw [LinearMap.trace_comp_comm']

omit [FiniteDimensional ℂ V] in
theorem lie_symmetric_g (hd : P.IsHoweDual Q) {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.g) (hy : Y ∈ Q.g) (f g : W →ₗ[ℂ] V) :
    P.homB Q f (lie X Y g) = P.homB Q g (lie X Y f) := by
  have he : P.bilAdjoint Q (lie X Y f) =
      X.comp (P.bilAdjoint Q f) - (P.bilAdjoint Q f).comp Y := by
    symm
    apply P.bilAdjoint_unique
    intro x y
    rw [lie_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.BilinForm.sub_left,map_sub]
    simp only [LinearMap.comp_apply]
    rw [eq_neg_of_add_eq_zero_left (hy _ _),eq_neg_of_add_eq_zero_right (hx _ _),
      P.bilAdjoint_spec,P.bilAdjoint_spec]
    abel
  rw [P.homB_swap Q hd (lie X Y f) g,homB_apply,homB_apply,he,lie_apply,
    LinearMap.sub_comp,LinearMap.comp_sub,map_sub,map_sub]
  simp only [LinearMap.comp_assoc]
  rw [LinearMap.trace_comp_comm' ((P.bilAdjoint Q f).comp g) X,LinearMap.comp_assoc]
  ring

omit [FiniteDimensional ℂ V] in
theorem lie_symmetric (hd : P.IsHoweDual Q) {X : Module.End ℂ W} {Y : Module.End ℂ V}
    (hx : X ∈ P.p) (hy : Y ∈ Q.p) (f g : W →ₗ[ℂ] V) :
    P.homB Q f (lie X Y g) = P.homB Q g (lie X Y f) := by
  exact lie_symmetric_g hd hx.1 hy.1 f g

end BMSZ.Analysis.SectionTen.Moment.Fock
