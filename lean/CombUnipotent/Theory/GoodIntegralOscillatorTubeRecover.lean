import CombUnipotent.Theory.GoodIntegralOscillatorTubePeak

/-! # Exact recovery of a finite function from a polynomial fibre test -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MeasureTheory Module
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
namespace FiniteFunction
open FineSections

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {f : K → ℂ}
open Analysis.SectionTen.Moment.Fock
variable {p : K → ℂ}
variable [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (A : Subalgebra ℂ (K → ℂ))

variable (ha : ∀ p ∈ A, FiniteFunction p) (ht : ∀ p ∈ A, ∀ k, (fun x ↦ p (x*k)) ∈ A)

include μ ha ht in
theorem recover (z : C(K,ℂ)) (hz : ⇑z ∈ A) (hs : (fun x ↦ conj (z x)) ∈ A)
    (h₁ : z 1 = 0) (hf : FiniteFunction f)
    (hv : ∀ k, z k = 0 → ∀ x, f (k⁻¹*x) = f x) : f ∈ A := by
  let S := A.toSubmodule
  change f ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let L := l.comp S.mkQ
  let g : C(K,ℂ) := ⟨_,hf.left.scalar L⟩
  have hg : g ∈ nullspace μ A := by
    apply (mem_nullspace ..).mpr
    intro p hp
    have he (k : K) : L (fun x ↦ p (x*k)) = 0 := by
      change l (S.mkQ (fun x ↦ p (x*k))) = 0
      rw [show S.mkQ (fun x ↦ p (x*k)) = 0 from
        (Submodule.Quotient.mk_eq_zero S).mpr (ht _ hp k),map_zero]
    refine (convolution μ hf (ha _ hp) L).trans ?_
    simp only [he,mul_zero,integral_zero]
  have h (k : K) (hk : z k = 0) : g k = L f := congrArg L (funext (hv k hk))
  have hd := at_fibre μ A z g hz hs hg 1 h₁
    (fun y hy ↦ (h y hy).trans (h 1 h₁).symm)
  exact (h 1 h₁).symm.trans hd

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
