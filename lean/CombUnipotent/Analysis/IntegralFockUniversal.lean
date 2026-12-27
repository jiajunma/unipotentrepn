import CombUnipotent.Analysis.IntegralFockDualPair

/-! # The polynomial Fock map from the vacuum of a Heisenberg module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical
open BMSZ.ClassicalSpace
open Complex (I)

variable {ι Z V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

namespace Oscillator

private theorem evaluate (d : ι → Module.End ℂ Z) (h : ∀ a b, Commute (d a) (d b))
    (v : Z) : ∃ φ : Pol ι →ₗ[ℂ] Z, φ 1 = v ∧ ∀ i p, φ (p * X i) = d i (φ p) := by
  let A := Algebra.adjoin ℂ (Set.range d)
  let : IsMulCommutative A := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    exact h a b
  let : CommSemiring A := { (inferInstance : Semiring A) with
    mul_comm := fun a b ↦ Subtype.ext (setLike_mul_comm a.prop b.prop) }
  let f := fun i ↦ (⟨d i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : A)
  let e := A.val.comp (MvPolynomial.aeval f)
  refine ⟨(LinearMap.applyₗ v).comp e.toLinearMap,?_,?_⟩
  · change e 1 v = _
    rw [map_one]
    rfl
  intro i p
  change e _ v = d i (e p v)
  rw [mul_comm,map_mul,show e (X i) = d i by simp [e,f]]
  rfl

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  (R : Oscillator P Q β) (hd : P.IsHoweDual Q)
  (ho : LinearMap.range β = P.polarization Q)

omit [FiniteDimensional ℂ V] in
private theorem separate (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (y : W →ₗ[ℂ] V) (hy : y ∈ P.creation Q) (h : R.op y 1 = 0) : y = 0 := by
  have hp : y ∈ P.polarization Q := by
    apply (P.orthogonal_polarization Q hd _).mp
    intro w hw
    rw [← ho] at hw
    obtain ⟨x,rfl⟩ := hw
    have e := R.upper _ hy x 1
    rw [h,map_zero,map_one,mul_one] at e
    have hn : 2 * R.c * P.d ≠ 0 := by
      intro hz
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
        (R.scale_commutator.symm.trans (by rw [hz,mul_zero]))
    exact (mul_eq_zero.mp e.symm).resolve_left hn
  exact (Submodule.disjoint_def.mp (P.isCompl_polarization_creation Q hd).disjoint) y hp hy

omit [FiniteDimensional ℂ V] in
private theorem expand (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (u : ι → W →ₗ[ℂ] V) (hu : ∀ i, u i ∈ P.creation Q)
    (he : ∀ i p, R.op (u i) p = p * X i)
    (y : W →ₗ[ℂ] V) (hy : y ∈ P.creation Q) :
    ∃ c : ι → ℂ, y = ∑ i, c i • u i := by
  let c := fun i ↦ (2*R.c*P.d) * P.homB Q (β (Pi.basisFun ℂ ι i)) y
  refine ⟨c,sub_eq_zero.mp (R.separate hd ho _ ((P.creation Q).sub_mem hy
    ((P.creation Q).sum_mem (fun i _ ↦ (P.creation Q).smul_mem (c i) (hu i)))) ?_)⟩
  simp only [map_sub,LinearMap.sub_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    he,one_mul,R.upper_eq _ hy,multiplier_apply,mul_one,c,sub_self]


/-- The vacuum determines an algebraic Fock map in any module with the same
central character. No hypothesis of positive definiteness is needed. -/
theorem realize (hi : LinearMap.ker β = ⊥)
    (ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ Z)
    (hr : Quantization.CCR (P.howeSpace Q hd) ρ)
    (v : Z) (hv : ∀ z, ρ (β z) v = 0)
    (ho : LinearMap.range β = P.polarization Q) :
    ∃ φ : Pol ι →ₗ[ℂ] Z, φ 1 = v ∧ ∀ w p, φ (R.op w p) = ρ w (φ p) := by
  have hp (z) : β z ∈ P.polarization Q := ho ▸ LinearMap.mem_range_self β z
  choose u hu he using R.coordinate hp hd hi
  have hc (i j) : Commute (ρ (u i)) (ρ (u j)) := by
    apply sub_eq_zero.mp
    rw [hr]
    change (2 * I * P.homB Q (u i) (u j)) • _ = _
    rw [(P.orthogonal_creation Q hd _).mpr (hu j) _ (hu i),mul_zero,zero_smul]
  obtain ⟨φ,hφ,hX⟩ := evaluate (fun i ↦ ρ (u i)) hc v
  have h1 (w) : φ (R.op w 1) = ρ w v := by
    have hw : w ∈ LinearMap.range β ⊔ P.creation Q := by
      rw [ho,(P.isCompl_polarization_creation Q hd).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_,⟨a,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c,rfl⟩ := R.expand hd ho u hu he y hy
    simp only [map_add,map_sum,map_smul,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,hv,zero_add,R.lower,pderiv_one,smul_zero,sum_const_zero,
      he,hX,hφ]
  refine ⟨φ,hφ,fun w p ↦ ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Pol ι) = c • (1 : Pol ι) by rw [← C_mul',mul_one]]
    simp only [map_smul,h1,hφ]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i ih =>
    have h := R.bracket hd ho w (u i) p
    rw [he,he] at h
    have e : ρ w (ρ (u i) (φ p)) - ρ (u i) (ρ w (φ p)) =
        (2*I*P.homB Q w (u i)) • φ p := DFunLike.congr_fun (hr w (u i)) (φ p)
    rw [eq_add_of_sub_eq h,map_add,map_smul,hX,hX,ih,← e,sub_add_cancel]


variable {R : Oscillator P Q β} {ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ Z}
  {φ : Pol ι →ₗ[ℂ] Z} (hφ : ∀ w p, φ (R.op w p) = ρ w (φ p))

include hφ in
omit [FiniteDimensional ℂ V] in
theorem realize_injective (hv : φ 1 ≠ 0) : Function.Injective φ := by
  suffices ∀ (n : ℕ) (p : Pol ι), (∀ m ∈ p.support, (m.sum fun _ e ↦ e) < n) →
      φ p = 0 → p = 0 from
    (injective_iff_map_eq_zero φ).mpr fun p ↦ this (p.totalDegree + 1) p
      (fun _ h ↦ Nat.lt_succ_of_le (le_totalDegree h))
  intro n
  induction n with
  | zero =>
    intro p hp _
    ext m
    exact not_not.mp fun h ↦ Nat.not_lt_zero _ (hp m (mem_support_iff.mpr h))
  | succ n ih =>
    intro p hp h
    have hz (i) : pderiv i p = 0 := by
      apply ih
      · intro m hm
        have hm' := mem_support_iff.mp hm
        rw [coeff_pderiv] at hm'
        have hd := hp _ (mem_support_iff.mpr (left_ne_zero_of_mul hm'))
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index (by rfl)] at hd
        exact Nat.lt_of_succ_lt_succ hd
      have he := hφ (β (Pi.basisFun ℂ ι i)) p
      rw [R.lower_basis,map_smul,h,map_zero] at he
      exact (smul_eq_zero.mp he).resolve_left R.scale_ne
    have he := constant_of_deriv p hz
    rw [← mul_one (C (p.coeff 0) : Pol ι),C_mul'] at he
    rw [he,map_smul] at h
    rw [he,(smul_eq_zero.mp h).resolve_right hv,zero_smul]

include hφ in
theorem realize_derived (hd : P.IsHoweDual Q)
    (S : Module.End ℂ W) (T : Module.End ℂ V) (p : Pol ι) :
    φ (R.derived hd S T p) = Quantization.quantize (P.howeSpace Q hd) ρ (lie S T) (φ p) := by
  simp only [derived,Quantization.quantize,Quantization.block_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,mul_apply_eq_comp,map_smul,map_sum,hφ]

include hφ in
theorem realize_action (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (hi : LinearMap.ker β = ⊥) (g : (W →ₗ[ℂ] V) → (W →ₗ[ℂ] V))
    (A : Module.End ℂ (Pol ι)) (B : Module.End ℂ Z)
    (ha : ∀ x, A * R.op x = R.op (g x) * A)
    (hb : ∀ x, B * ρ x = ρ (g x) * B)
    (h : φ (A 1) = B (φ 1)) (p : Pol ι) : φ (A p) = B (φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Pol ι) = c • (1 : Pol ι) by rw [← C_mul',mul_one]]
    simp only [map_smul,h]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i ih =>
    obtain ⟨y,_,hy⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z) hd hi i
    rw [← hy,← mul_apply_eq_comp,ha,mul_apply_eq_comp,hφ,hφ,ih,
      ← mul_apply_eq_comp,← hb,mul_apply_eq_comp]

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
