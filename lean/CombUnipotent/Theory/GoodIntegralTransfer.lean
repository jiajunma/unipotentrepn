import CombUnipotent.Theory.GoodIntegralNormalization

/-! # The final determinant on the fixed representative of a packet -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Orbit
variable {S : Stage} {X : Smooth S} {G : Type} [Group G] {Y : Action G} {e : Fin 2}

/-- Keep the original vector space and record the final determinant
when comparing the two actions. -/
structure Transport (X : Smooth S) (e : Fin 2) (Y : Action G) where
  group : S.G ≃* G
  i : X.E ≃L[ℂ] Y.V
  action : ∀ g x, Y.act (group g) (i x) = S.det g ^ e.val • i (X.π g x)

namespace Transport

def ofPresentation (p : Presentation (FinalTwist.byBit X e) Y) : Transport X e Y := by
  by_cases h : e = 1
  · subst e
    rw [FinalTwist.one] at p
    refine ⟨p.group,p.e,fun g x ↦ ?_⟩
    rw [show (1 : Fin 2).val = 1 by rfl,pow_one]
    exact (p.comm g x).symm.trans (map_smul p.e (S.det g) (X.π g x))
  · have he : e = 0 := by omega
    subst e
    rw [FinalTwist.zero] at p
    exact ⟨p.group,p.e,fun g x ↦ by simp [p.comm]⟩

theorem ofPresentation_group (p : Presentation (FinalTwist.byBit X e) Y) :
    (ofPresentation p).group = p.group := by
  unfold ofPresentation
  split
  · subst e
    simp
    rfl
  · have he : e = 0 := by omega
    subst e
    simp
    rfl

variable (D : Transport X e Y) (w : Witness X)

/-- The packet convention is linear in the first variable. -/
def form : Hermitian Y.V where
  B x y := metric w (D.i.symm y) (D.i.symm x)
  add x y z := by rw [map_add,map_add]
  smul a x y := by rw [map_smul,map_smul,smul_eq_mul]
  herm x y := w.form.hermitian _ _

theorem form_apply (x y : X.E) : (D.form w).B (D.i y) (D.i x) = metric w x y := by
  simp [form]

theorem coefficient_eq (g : S.G) (x y : X.E) :
    (D.form w).B (Y.act (D.group g) (D.i y)) (D.i x) = S.det g ^ e.val * coefficient w g x y := by
  rw [D.action,Hermitian.smul,D.form_apply]
  rfl

theorem det_norm (g : S.G) : ‖S.det g ^ e.val‖ = 1 := by
  rw [norm_pow,show ‖S.det g‖ = 1 from (FinalTwist.determinant S).unit g,one_pow]

theorem invariant (g : G) (x y : Y.V) :
    (D.form w).B (Y.act g x) (Y.act g y) = (D.form w).B x y := by
  obtain ⟨g,rfl⟩ := D.group.surjective g
  obtain ⟨x,rfl⟩ := D.i.surjective x
  obtain ⟨y,rfl⟩ := D.i.surjective y
  rw [D.action,D.action,Hermitian.smul,Hermitian.smul_right,D.form_apply,D.form_apply,
    ← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,det_norm,one_pow,Complex.ofReal_one,
    one_mul]
  exact w.form.invariant _ _ _

theorem positive : (D.form w).Definite 1 ⊤ := by
  intro y _ hy
  rw [one_mul]
  exact w.form.positive _ (fun h ↦ hy (D.i.symm.injective (h.trans (map_zero _).symm)))

theorem continuous : Continuous (fun z : Y.V × Y.V ↦ (D.form w).B z.1 z.2) :=
  w.form.continuous.comp ((D.i.symm.continuous.comp continuous_snd).prodMk
    (D.i.symm.continuous.comp continuous_fst))

end Transport

end BMSZ.Theory.GoodIntegral
