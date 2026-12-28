import CombUnipotent.Theory.GoodIntegralOscillatorDuality
import CombUnipotent.Theory.GoodIntegralOscillatorAntilinear

/-! # The opposite antilinear intertwiner on the full Hausdorff quotients -/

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

variable {E : Model l ≃L⋆[ℂ] Model m}
  (e : ∀ g x, E ((P.atPoint g).op x) = (Q.atPoint (p.move g)).op (E x))

include e in
theorem forward :
    Quotient.Related E (Symplectic.source P) (Symplectic.source Q) :=
  fun g ↦ ⟨p.elem g,fun x ↦ e (1,g) x⟩

include e in
theorem backward :
    Quotient.Related E.symm (Symplectic.source Q) (Symplectic.source P) := by
  intro g
  obtain ⟨g,rfl⟩ := p.onto g
  refine ⟨g,fun x ↦ ?_⟩
  apply E.injective
  rw [E.apply_symm_apply]
  have he := e (1,g) (E.symm x)
  rw [E.apply_symm_apply] at he
  exact he.symm

def full : Space P ≃L⋆[ℂ] Space Q :=
  Quotient.equivalence E (p.forward e) (p.backward e)

theorem full_mk (x : Model l) :
    p.full e (proj (Symplectic.source P) x) = proj (Symplectic.source Q) (E x) := rfl

theorem commutes (g : R.G) (x : Space P) :
    p.full e (residual P g x) = residual Q g (p.full e x) := by
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source P)).mkQ_surjective x
  have he := e (g,1) v
  have hm : p.move (g,1) = (g,1) := Prod.ext rfl (map_one p.elem)
  rw [hm] at he
  exact congrArg (proj (Symplectic.source Q)) he

end Change.Lift
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
