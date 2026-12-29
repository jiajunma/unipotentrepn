import CombUnipotent.Analysis.NativeUnit

/-! # The reverse quotient is the integral lift of the scalar line on G_[s] -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open MeasureTheory RootDensity ActualExtension Symplectic Heisenberg
open Symplectic.Two TensorIdentification QuotientDual Sharp
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)

attribute [local instance] Two.model_poly
local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)

include d in
theorem scalar_size (he : 0 < ActualMargins.second S.sig A.sig U.sig) :
    2 * S.linearPart.sig.kind.nu S.linearPart.sig.dim < (R.sig.dim : ℝ) := by
  change 2 * (linearSource S.sig).kind.nu (linearSource S.sig).dim < _
  rw [(linearSource_invariants S.sig).1, (linearSource_invariants S.sig).2.2.2,
    d.signature.dim, Nat.cast_add]
  exact sub_pos.mp he

include d in
theorem scalar_convergence (he : 0 < ActualMargins.second S.sig A.sig U.sig) :
    Convergent S.linearPart.native.geometry S.linearPart.sig.kind.mult
      (S.linearPart.sig.kind.nu S.linearPart.sig.dim) R.sig.dim S.linearPart.native.profile
      (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) :=
  (example_6_10 S.linearPart S.linear_kind (d.scalar_size he)).2.2

abbrev ScalarIntegral (a b : Seminorm ℂ (CompletedTensor ℂ (Model n))) (c : ℝ) :=
  MatrixIntegral S.linearPart.dg (coefficients (unitRep S.linearPart) (LinearMap.mul ℂ ℂ))
    (fun h ↦ (d.linearOscillator p).coeff (1,h)) a b c

variable {P : Pairing (Product l m) (Product l m)}
  (X : Product l m ≃L[ℂ] Model n) (M : Ambient (move X d.ambient d.j) P S.dg)

/-- Compare all ambient translates, including those away from the two blocks. -/
theorem scalar_equiv {a b c} (I : d.ScalarIntegral p a b c) :
    ∃ e : PairedEquiv M.left M.right (Pairing.reduce P)
      ((Symplectic.target (d.linearOscillator p)).onQuotient I)
      ((Symplectic.target (d.linearOscillator p)).onRight I) (Pairing.reduce I.form),
      (∀ u, e.left (P.ker.mkQ u) = I.form.ker.mkQ (pureTensor 1 (X u))) ∧
      ∀ v, e.right (P.flip.ker.mkQ v) = I.form.flip.ker.mkQ (pureTensor 1 (dual X v)) := by
  let L := X.trans (unit (Model n)).symm
  let Y := (dual X).trans (unit (Model n)).symm
  have hL (u) : L u = pureTensor 1 (X u) := by
    apply (unit (Model n)).injective
    simp [L, unit_pure]
  have hY (v) : Y v = pureTensor 1 (dual X v) := by
    apply (unit (Model n)).injective
    simp [Y, unit_pure]
  simp_rw [← hL, ← hY]
  refine pair_quotients M.paired
    (QuotientDual.paired (Symplectic.target (d.linearOscillator p)) I) I.continuous_form L Y ?_
  intro g u v
  rw [hL, hY]
  rw [M.coefficient, Positive.Target.onQuotient_mk, Pairing.reduce_mk,
    Positive.Target.onTensor_pure, I.formula]
  simp only [TensorIdentification.coeff_apply]
  rw [← d.linear_integral p g (X u) (dual X v)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun h ↦ ?_
  have hu : coefficients (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) h 1 1 = 1 :=
    congrFun (unit_value S.linearPart) h
  simp only [hu, one_mul]
  exact (d.linearOscillator p).move.first g h _ _

/-- The right-hand construction in (7.7) uses the actual scalar integral
on the matrix group. The paired equivalence transports every coefficient. -/
theorem scalar_lift (he : 0 < ActualMargins.second S.sig A.sig U.sig) :
    ∃ a b c, ∃ I : d.ScalarIntegral p a b c,
      0 < c ∧ Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧
      Nonempty (PairedEquiv M.left M.right (Pairing.reduce P)
        ((Symplectic.target (d.linearOscillator p)).onQuotient I)
        ((Symplectic.target (d.linearOscillator p)).onRight I) (Pairing.reduce I.form)) := by
  obtain ⟨a,b,c,I,hc,hp,_⟩ := unit_integral (d.linear_model p) d.linear_dual (d.scalar_size he)
  exact ⟨a,b,c,I,hc,hp,⟨(d.scalar_equiv p X M I).choose⟩⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
