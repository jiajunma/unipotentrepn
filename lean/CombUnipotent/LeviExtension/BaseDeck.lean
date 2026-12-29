import CombUnipotent.AC.Deck
import CombUnipotent.LeviExtension.BaseMatrix

/-! # Separating the two sheets over a classical matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem square_matrix (hs : ClassicalCover s) :
    MatrixMap s (fun g ↦ s.vacuum g ^ 2) := by
  obtain ⟨p,hp⟩ := hs.square
  simp_rw [← hp]
  exact polynomial_matrix s p

/-- Split every regular function as a matrix polynomial plus the
vacuum times another matrix polynomial, allowing the inverse vacuum. -/
theorem split_sheets (hs : ClassicalCover s) {f : G → ℂ} (hf : f ∈ CoverRing.ring s) :
    ∃ p q : G → ℂ, MatrixMap s p ∧ MatrixMap s q ∧ ∀ g, f g = p g + s.vacuum g * q g :=
  Joint.expand hs hf

omit [FiniteDimensional ℂ V] in
theorem equal_matrix {f : G → ℂ} (hf : MatrixMap s f) (x y : G)
    (h : s.rep x = s.rep y) : f x = f y := by
  obtain ⟨p,hp⟩ := matrix_polynomial hf
  rw [← hp,← hp,h]

theorem matrix_of_invariant (hs : ClassicalCover s)
    {f : G → ℂ} (hf : f ∈ CoverRing.ring s)
    (hinv : ∀ g c, s.rep c = 1 → f (g*c) = f g) : MatrixMap s f := by
  obtain ⟨p,q,hp,hq,e⟩ := split_sheets hs hf
  rcases hs.sheets with ⟨r,hr⟩ | ⟨c,hc,hv,_⟩
  · have hu : MatrixMap s s.vacuum := by
      rw [show (⇑s.vacuum) = fun g ↦ ev (s.rep g).toLinearMap r from
        funext fun g ↦ (hr g).symm]
      exact polynomial_matrix s r
    exact (funext e).symm ▸ hp.add (hu.smul hq)
  · suffices f = p by rwa [this]
    funext g
    have h : s.rep (g*c) = s.rep g := by rw [map_mul,hc,mul_one]
    have eq := hinv g c hc
    rw [e,e,equal_matrix hp _ _ h,equal_matrix hq _ _ h,map_mul,hv] at eq
    rw [e]
    linear_combination -eq / 2

end BMSZ.Theory.LeviExtension.CompactBase
