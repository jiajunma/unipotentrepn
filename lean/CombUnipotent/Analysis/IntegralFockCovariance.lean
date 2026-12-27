import CombUnipotent.Analysis.IntegralFockOscillator

/-! # Recovering the exact two Weyl symbols from Heisenberg covariance -/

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

variable [FiniteDimensional ℂ W] [Fintype ι]

namespace Oscillator

def Intertwines (R : Oscillator P Q β) (D : Module.End ℂ (Pol ι))
    (X : Module.End ℂ W) (Y : Module.End ℂ V) : Prop :=
  ∀ f p, D (R.op f p) - R.op f (D p) = R.op (lie X Y f) p

variable {D : Module.End ℂ (Pol ι)} {X₀ : Module.End ℂ W} {Y : Module.End ℂ V}
    {R : Oscillator P Q β} (h : R.Intertwines D X₀ Y)

include h

theorem Intertwines.deriv (C : Chart P Q α β) (hx : X₀ ∈ P.p) (hy : Y ∈ Q.p) {q : Pol ι}
    (hq : Principal Q P β X₀ Y q) (i : ι) : pderiv i (D 1) = pderiv i q := by
  let x := Pi.basisFun ℂ ι i
  have hc : lie X₀ Y (β x) ∈ P.creation Q := by
    rw [P.mem_creation_iff_eigen,lie_grade hx hy,(P.mem_polarization_iff_eigen Q _).mp
      (C.polarized _),map_smul,neg_smul,neg_neg]
  have he := h (β (Pi.basisFun ℂ ι i)) 1
  rw [R.lower_basis,R.lower_basis,pderiv_one,smul_zero,map_zero,zero_sub] at he
  apply MvPolynomial.funext
  intro z
  have ht := congrArg (eval z) he
  rw [map_neg,← C_mul',map_mul,eval_C,R.upper _ hc,map_one (eval z),mul_one] at ht
  apply mul_left_cancel₀ R.scale_ne
  rw [neg_eq_iff_eq_neg.mp ht,hq.deriv C.dual hx hy]
  unfold x
  ring

variable [FiniteDimensional ℂ V]

theorem Intertwines.off (C : Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
    (hx : X₀ ∈ P.p) (hy : Y ∈ Q.p) : ∃ b, OffDiagonal D b := by
  choose y hy' he using R.coordinate C.polarized C.dual (LinearMap.ker_eq_bot.mpr C.injective)
  have hp (i) : lie X₀ Y (y i) ∈ LinearMap.range β := by
    rw [ho,P.mem_polarization_iff_eigen,lie_grade hx hy,(P.mem_creation_iff_eigen Q _).mp
      (hy' i),map_smul,neg_smul]
  choose x hxo using fun i ↦ (LinearMap.mem_range.mp (hp i))
  refine ⟨fun i j ↦ R.c * x i j,fun i p ↦ ?_⟩
  have hi := h (y i) p
  rw [he,he,← hxo,R.lower] at hi
  exact (sub_eq_iff_eq_add.mp hi).trans (add_comm _ _)

theorem Intertwines.normal (C : Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
    (hx : X₀ ∈ P.p) (hy : Y ∈ Q.p) {q : Pol ι} (hq : Principal Q P β X₀ Y q) :
    ∃ E : Tail ι, D = E.op q := by
  obtain ⟨b,hb⟩ := h.off C ho hx hy
  exact hb.normal _ _ q (h.deriv C hx hy hq)

omit h

theorem source [Algebra (Poly V) (Pol ι)] (C : Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β) (u : Coordinate V)
    (hd : R.Intertwines D 0 (traceDirection Q u).val) :
    ∃ E : Tail ι, D = E.op (-creation u) :=
  hd.normal C ho P.p.zero_mem (traceDirection Q u).prop (C.src_principal hα u)

theorem target [Algebra (Poly W) (Pol ι)] (C : Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) (u : Coordinate W)
    (hd : R.Intertwines D (traceDirection P u).val 0) :
    ∃ E : Tail ι, D = E.op (creation u) :=
  hd.normal C ho (traceDirection P u).prop Q.p.zero_mem (C.tgt_principal hβ u)

end Oscillator
end BMSZ.Analysis.SectionTen.Moment.Fock
