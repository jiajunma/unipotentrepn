import CombUnipotent.Theory.GoodIntegralOscillatorOppositeFull

/-! # The two opposite lower full lifts are complex conjugates -/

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
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q}
  (Z : F.Residue (Lower xs)) (r : Lower xs) (h : SiegelResidual.SignsMatch Z)
  (hr : R.sig.kind = .Dstar)

open SiegelResidual (reverse gamma)

include h in
theorem change : Nonempty (Change (Z.H (reverse r)) (Z.H r)) := by
  refine Change.exists_of_signatures ((Z.kind _).trans (Z.kind _).symm) ?_
  exact (h _).trans (congrArg Prod.swap (h r)).symm

include h hr in
theorem partner :
    ∃ E : Z.space (reverse r) ≃L⋆[ℂ] Z.space r,
      E (gamma Z (reverse r)) = gamma Z r ∧
        ∀ g x, E (SiegelResidual.row Z (reverse r) g x) = SiegelResidual.row Z r g (E x) := by
  obtain ⟨D⟩ := change Z r h
  obtain ⟨p⟩ := D.lift (Z.phase r).middle (Z.kind r)
  let d := Z.d (reverse r)
  let d' := Z.d r
  let a := Z.phase (reverse r)
  let b := Z.phase r
  have hs := Fock.matching_ambient d.signature d.src d.tgt
  have ht := Fock.matching_ambient d'.signature d'.src d'.tgt
  have he : R.sig.p = R.sig.q := by
    have hv := R.sig.valid
    rw [hr] at hv
    exact hv
  have hm := a.ambient.normalized a.large.standard a.middle.standard hs
  have hn := b.ambient.normalized b.large.standard b.middle.standard ht
  obtain ⟨E,hv,hx⟩ := p.balanced d.D₀ d'.D₀ hm hn hs he
    (SiegelResidual.opposite_sign Z r h hr)
  refine ⟨p.full hx,?_,p.commutes hx⟩
  have eh := p.full_mk hx (Vacuum.vector (Z.n (reverse r)))
  rw [hv] at eh
  exact eh

end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
