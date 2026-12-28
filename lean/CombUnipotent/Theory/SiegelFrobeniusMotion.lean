import CombUnipotent.Theory.SiegelFourierRallis
import CombUnipotent.Theory.GoodOscillatorPair

/-! # Weak derivatives on the doubled oscillator including the metaplectic parity change -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

open ClassicalSpace Moment.Fock.Schrodinger GoodOscillator
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

include d in
theorem equal_copies : R.sig.copies = S.sig.copies := by
  have h : (R.sig.copies : ℝ) = S.sig.copies := by
    rw [R.sig.copies_eq,S.sig.copies_eq,d.signature.mult,d.src]
    cases S.sig.kind <;> rfl
  exact_mod_cast h

theorem diagonal (z : R.G × S.G) : Diagonal (d.ambient.atPoint z) := by
  let P := d.D₀.equalFrames (equal_copies d)
  let F := (P.frames z).some
  obtain ⟨ζ,hζ,he⟩ := F.vacuum P.unitary
  refine ⟨F.w,F.pair.nonneg,?_,F.j,F.k,F.split⟩
  rw [he.abs hζ,← Vacuum.spectral_product F.pair F.sa F.sb.dual]

/-- The doubled group may have even orthogonal type when the smaller
orthogonal group is odd. Equal Cartan multiplicities suffice here. -/
theorem derivative {γ : ℝ → R.G} (Y : Direction γ) :
    ∃ Z : Model n →L[ℂ] Model n, ∀ u (L : Model n →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L ((Symplectic.target d.ambient).act (γ t) u)) (L (Z u)) 0 := by
  obtain ⟨Z,hZ⟩ := real_tangent Y
  have hi (t : ℝ) : γ (-t) = (γ t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Y.add,neg_add_cancel,Y.zero])
  let T : Line d.D₀.basis := {
    move t := d.ambient.atPoint (γ t,1)
    one v := by rw [Y.zero]; exact d.ambient.one _
    add t s v := by rw [Y.add]; simpa using d.ambient.mul (γ t,1) (γ s,1) v
    strong u := (d.ambient.strong u).comp (Y.cont.prodMk continuous_const)
    phase t := pair d.D₀.howe (R.native.defining.data.rep (γ t)) 1
    zero := by rw [Y.zero,map_one]; rfl
    cover t x z := by simpa only [map_one] using d.D₀.implements (γ t,1) x z
    Z := pushTarget S.V Z.val
    lie := by erw [pushTarget_eq]; exact Moment.Fock.lie_mem d.D₀.howe Z.prop S.space.g.zero_mem
    diff u L := by
      let B : Module.End ℂ R.V →ₗ[ℂ] ℂ := (L.comp (LinearMap.applyₗ u)).comp
        (LinearMap.llcomp ℂ R.V R.V S.V).flip
      have ht := (hZ B).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
      simp only [Function.comp_def,Pi.neg_apply,hi,map_inv,neg_smul,one_smul] at ht
      erw [pushTarget_eq,Moment.Fock.lie_apply,LinearMap.zero_comp,zero_sub,map_neg]
      exact ht }
  exact in_polarization T (fun t ↦ diagonal d (γ t,1))

end BMSZ.Theory.SiegelFrobenius
