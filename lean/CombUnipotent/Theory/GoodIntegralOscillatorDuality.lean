import CombUnipotent.Theory.GoodIntegralOscillatorAnti

/-! # Opposite normalized oscillators in balanced ambient signature -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Change.Lift

variable {D : Change S T} (p : D.Lift) {P : Oscillator (R.G × S.G) l}
  {Q : Oscillator (R.G × T.G) m}
  (B : DualPair R.native.defining S.native.defining P)
  (C : DualPair R.native.defining T.native.defining Q)

open Module

include D B C in
theorem modes : l = m := by
  have h₁ := B.basis.e.finrank_eq
  have h₂ := C.basis.e.finrank_eq
  change finrank ℂ (CPhase l) = finrank ℂ (R.V →ₗ[ℂ] S.V) at h₁
  change finrank ℂ (CPhase m) = finrank ℂ (R.V →ₗ[ℂ] T.V) at h₂
  have he := h₁.trans ((D.post R).finrank_eq.trans h₂.symm)
  simp only [CPhase,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at he
  omega

include B C in
theorem general (h : Fock.Matching R.sig S.sig)
    (e : ∀ a ∈ R.native.K, ∀ b ∈ S.native.K,
      P.vacuum (a,b) = conj (Q.vacuum (a,p.elem b))) :
    ∃ E : Model l ≃L⋆[ℂ] Model m, E (Vacuum.vector l) = Vacuum.vector m ∧
      ∀ g x, E ((P.atPoint g).op x) = (Q.atPoint (p.move g)).op (E x) := by
  have hw := modes (D := D) B C
  subst m
  exact p.intertwiner B C h e

theorem on_compact {X : CompactLine R.native.defining} {Y : CompactLine S.native.defining}
    (u : Normalized P X Y) (hr : R.sig.p = R.sig.q)
    {a : R.G} (ha : a ∈ R.native.K) {b : S.G} (hb : b ∈ S.native.K) :
    P.vacuum (a,b) = P.vacuum (a,1) := by
  rw [u.value ha hb,u.value ha (Kernel.compact _).one_mem]
  simp only [zeta,exponent_balanced _ hr,zpow_zero]

include B C in
theorem balanced {X : CompactLine R.native.defining} {Y : CompactLine S.native.defining}
    {Z : CompactLine T.native.defining}
    (u : Normalized P X Y) (v : Normalized Q X Z)
    (h : Fock.Matching R.sig S.sig) (hr : R.sig.p = R.sig.q)
    (e : ∀ a : R.native.K, P.vacuum (a.val,1) = (Q.vacuum (a.val,1))⁻¹) :
    ∃ E : Model l ≃L⋆[ℂ] Model m, E (Vacuum.vector l) = Vacuum.vector m ∧
      ∀ g x, E ((P.atPoint g).op x) = (Q.atPoint (p.move g)).op (E x) := by
  apply p.general B C h
  intro a ha b hb
  have hv := (Fock.vacuum_line C (h := a) ha (Kernel.compact _).one_mem).2
  rw [on_compact u hr ha hb,on_compact v hr ha (p.compact b hb),← Complex.inv_eq_conj hv]
  exact e ⟨a,ha⟩

end Change.Lift
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
