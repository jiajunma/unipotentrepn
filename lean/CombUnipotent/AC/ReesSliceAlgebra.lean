import CombUnipotent.AC.ReesCommutingLetters
import CombUnipotent.AC.ReesExpansion
import CombUnipotent.AC.ReesTranslateLetter
import CombUnipotent.AC.ReesIntertwine

/-! # The trace symbol and its compact equivariance in an operator quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
variable {R : Type} [Ring R] [Algebra ℂ R] (D : Q.g →ₗ[ℂ] R)

/-- The target may also contain compact operators and need not commute. -/
theorem slice_algebra (h : ∀ x y, Commute (D x) (D y)) :
    ∃ ι : RingOf Q →ₐ[ℂ] R, ∀ l, ι (coordinate Q l) = D (HC.direction Q l) := by
  let d := frameOf (Q := Q) (Module.finBasis ℂ Q.p)
  obtain ⟨F,hF⟩ := evaluate_commuting (k := ℂ) (fun i ↦ D (HC.direction Q (d.linear i)))
    (fun _ _ ↦ h _ _)
  exact ⟨F.comp (basisEquiv d).symm.toAlgHom,expand_coordinates D d F hF⟩

variable {G : Type} [Group G] (s : Cover G Q) (u : G →* Rˣ)

theorem slice_equivariant
    (hD : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (u g : R) =
        (u g : R) * D x)
    (ι : RingOf Q →ₐ[ℂ] R) (hι : ∀ l, ι (coordinate Q l) = D (HC.direction Q l)) :
    ∀ g x, ι (Affine.action s g x) = (u g : R) * ι x * (↑(u g)⁻¹ : R) := by
  intro g x
  have hl (l) : (ι.comp (Affine.action s g)) (coordinate Q l) * (u g : R) =
      (u g : R) * ι (coordinate Q l) := by
    rw [AlgHom.comp_apply,action_letter,hι,hι,HC.direction_conj]
    exact hD g (HC.direction Q l)
  have hi := intertwine_slice (ι.comp (Affine.action s g)) ι (u g : R) hl x
  simpa only [AlgHom.comp_apply, mul_assoc, Units.mul_inv, mul_one] using
    congrArg (fun z : R ↦ z * (↑(u g)⁻¹ : R)) hi

end BMSZ.AC.Rees
