import CombUnipotent.Analysis.SharpNative

/-! # Vacuum coefficients at both stages of the doubling calculation -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

def oscillator (S A : ClassicalGroup) (x : S.G × A.G) :=
  exp (joint S.sig.kind.alpha S.sig.kind.beta S.sig.dim A.sig.dim
    (S.native.coord x.1) (A.native.coord x.2))

theorem rate (h : A.sig.kind = S.sig.kind.dual) (x : S.G × A.G) :
    Oscillator.rate S.sig.copies S.sig.zeroWeights A.sig.zeroWeights
      (S.native.coord x.1) (A.native.coord x.2) = oscillator S A x := by
  unfold Oscillator.rate oscillator Kind.alpha Kind.beta
  rw [weights_dim S.sig,dual_copies h,weights_dim A.sig,A.sig.copies_eq,h,Kind.dual_mult]

include P h in
theorem vacuum_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, oscillator S A x ≤ ‖B.vacuum x‖ ∧
      ‖B.vacuum x‖ ≤ K * oscillator S A x := by
  obtain ⟨p,q,_,_,hu,hl⟩ := P.estimate h
  refine ⟨p (Vacuum.vector l) * q (Vacuum.vector l),mul_nonneg (apply_nonneg _ _)
    (apply_nonneg _ _),fun x ↦ ?_⟩
  rw [← rate h]
  exact ⟨hl x,hu x _ _⟩

theorem last_rate (h' : U.sig.kind = S.sig.kind.dual) (g : S.G) :
    oscillator U S (1,g) =
      exp (-S.sig.kind.alpha * U.sig.dim * mass (S.native.coord g)) := by
  have e : U.native.coord 1 = 0 := U.native.defining.data.identity
  have hz : mixed (0 : Coord U.sig.rank) (S.native.coord g) = 0 := by
    simp [mixed]
  simp only [oscillator,e,joint,hz]
  rw [show mass (0 : Coord U.sig.rank) = 0 by simp [mass],Kind.alpha,Kind.alpha,h',Kind.dual_mult]
  ring_nf

end BMSZ.Analysis.Sharp
