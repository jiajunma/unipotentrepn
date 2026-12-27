import CombUnipotent.Analysis.SharpOptimal
import CombUnipotent.Analysis.IntegralTenSingle

/-! # The critical coefficient in the actual quotient pairing -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

open QuotientDual
attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c μ η : ℝ}
  {Φ : A.G → Pairing E V}
  (I : MatrixIntegral A.dg Φ (fun g ↦ B.coeff (1,g)) p q c)
  (x : E) (y : V)

omit [TopologicalSpace E] [TopologicalSpace V] in
theorem slice_eq (g : S.G) :
    slice B (fun h ↦ Φ h x y) g =
      fun h ↦ Φ h x y * B.coeff (1,h) (B.move.left g (Vacuum.vector l)) (Vacuum.vector l) := by
  funext h
  rw [slice,Oscillator.vacuum,B.move.first,mul_comm]

include I in
theorem slice_integrable (g : S.G) :
    Integrable (slice B (fun h ↦ Φ h x y) g) A.dg := by
  rw [slice_eq]
  exact I.integrable _ _ _ _

theorem coefficient (g : S.G) :
    Pairing.reduce I.form (((Symplectic.target B).onQuotient I) g
        (I.form.ker.mkQ (pureTensor x (Vacuum.vector l))))
      (I.form.flip.ker.mkQ (pureTensor y (Vacuum.vector l))) =
    average B (fun h ↦ Φ h x y) g := by
  rw [Positive.Target.onQuotient_mk,Pairing.reduce_mk,Positive.Target.onTensor_pure,
    I.formula,average,slice_eq]
  rfl

theorem upper_quotient
    (hb : Bounded S.native.geometry S.sig.kind.mult η S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)) :
    Upper S η (average B (fun h ↦ Φ h x y)) := by
  have h := upper_of_bounded hb (I.form.ker.mkQ (pureTensor x (Vacuum.vector l)))
    (I.form.flip.ker.mkQ (pureTensor y (Vacuum.vector l)))
  simpa only [coefficient] using h

include P h in
theorem quotient_optimal (hS : 0 < S.sig.rank) (hT : 0 < A.sig.rank)
    (ha : Attains A μ (fun g ↦ Φ g x y)) (hf : Measurable (fun g ↦ Φ g x y))
    (hp : Aligned B (fun g ↦ Φ g x y))
    (hb : Bounded S.native.geometry S.sig.kind.mult η S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)) :
    η ≤ Symplectic.corrected S.sig A.sig μ :=
  aligned_optimal P h hS hT ha hf (slice_integrable I x y) hp (upper_quotient I x y hb)

end BMSZ.Analysis.Sharp
