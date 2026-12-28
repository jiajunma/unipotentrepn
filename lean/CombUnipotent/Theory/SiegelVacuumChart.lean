import CombUnipotent.Theory.SiegelCharacterEndpoint

/-! # The actual Cartan estimate for every vector in the doubled oscillator -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

def rate (S R : ClassicalGroup) (g : S.G) :=
  exp (-(S.sig.kind.mult/2) * R.sig.dim * Analysis.mass (S.native.coord g))

abbrev coefficients (g : S.G) := d.ambient.coeff (1,g)

include d in
theorem copies : R.sig.copies = S.sig.copies := by
  have he : (R.sig.copies : ℝ) = (S.sig.copies : ℝ) := by
    rw [R.sig.copies_eq,S.sig.copies_eq,d.signature.mult,d.src,Kind.dual_mult]
  exact_mod_cast he

theorem control : Nonempty (Controlled (coefficients d) (rate S R)) := by
  have h := (d.D₀.equalFrames (copies d)).chart
  rw [weights_dim R.sig,copies d,weights_dim S.sig,S.sig.copies_eq] at h
  obtain ⟨p⟩ := h.controlled (fun x y ↦ (d.ambient.coeff_continuous x y).measurable)
  refine ⟨⟨p.p,p.r,p.hp,p.hr,fun _ ↦ (exp_pos _).le,?_,
    fun x y ↦ ((d.ambient.coeff_continuous x y).comp
      (continuous_const.prodMk continuous_id)).measurable⟩⟩
  intro g x y
  simpa [coefficients,rate,R.native.defining.data.identity,Analysis.joint,Analysis.mass,Analysis.mixed] using
    p.bound (1,g) x y

include d h in
theorem over :
    Convergent S.native.geometry S.sig.kind.mult
      (S.sig.kind.nu S.sig.dim + S.sig.kind.extra) R.sig.dim S.native.profile
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) :=
  d.data.trivial S.native.geometry h.member (h.ambient d.signature).1

end BMSZ.Theory.SiegelVacuum
