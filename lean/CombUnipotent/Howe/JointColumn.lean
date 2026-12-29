import CombUnipotent.Howe.JointRow

/-!
# The symplectic restriction of the common coefficient

Use precisely the same functional on the same endomorphisms.
The row size occurs in the weight through the trace correction.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}
open BMSZ.Theory.Paper.JAMS
variable {m n : ℕ}
open BMSZ.AC BMSZ.Theory.GoodOscillator BMSZ.Howe.CenterTransfer
open BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator BMSZ.Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
namespace TensorChart
variable (t : TensorChart P Q H) {o : Orthogonal P m} {s : Symplectic Q n}
  {u : List ℕ} (hu : u.Pairwise (· ≥ ·)) (r : u.length ≤ m/2) (c : u.length ≤ n/2)
  [FiniteDimensional ℂ E]

variable {k : matrixLie Q →ₗ[ℂ] B} {T : Triangle g (n/2)}
  (a : SymplecticChart s k T)
  (w : B →ₐ[ℂ] End ℂ (Poly (Fin m × Fin (n/2))))
include hu a

theorem col_highest (o : Orthogonal P m)
    (h : ∀ X : matrixLie Q, ∃ Y ∈ H.g, t.ColAction Y X.val ∧
      w (k X) = Quantization.quantize H (letters (t.phase o s a.even)) Y) :
    Highest T (shift m (n/2) u) ((test u r c).comp w.toLinearMap) := by
  refine block_highest (t.phase o s a.even) (labels r c) T _ w (parts u)
    (antitone_parts hu) (labels_injective r c) ?_ ?_ ?_
  · intro x
    obtain ⟨X,e,hx⟩ := a.pos x
    obtain ⟨Y,hy,hc,hw⟩ := h X
    exact ⟨Y,hy,e ▸ hw,t.col_positive o s a.even r c hc hx⟩
  · intro x
    obtain ⟨X,e,hx⟩ := a.neg x
    obtain ⟨Y,hy,hc,hw⟩ := h X
    exact ⟨Y,hy,e ▸ hw,t.col_negative o s a.even r c hc hx⟩
  intro x
  obtain ⟨X,e,hx⟩ := a.diag x
  obtain ⟨Y,hy,hc,hw⟩ := h X
  refine ⟨Y,hy,e ▸ hw,_,_,t.col_torus o s a.even r c hc hx,?_⟩
  rw [a.evaluate m u c x X e,t.col_trace o s a.even hc]
  simp

end TensorChart

end BMSZ.Howe.JointTest
