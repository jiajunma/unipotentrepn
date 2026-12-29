import CombUnipotent.Howe.JointWeight

/-!
# The orthogonal restriction of the common coefficient

Only the infinitesimal matrix actions on simple tensors enter
this calculation. The orthogonal dimension may be odd or even.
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

def test (u : List ℕ) (r : u.length ≤ m/2) (c : u.length ≤ n/2) :=
  coefficient (flag (labels r c) (parts u))

variable [FiniteDimensional ℂ V]
  {k : matrixLie P →ₗ[ℂ] B} {T : Triangle g (m/2)}
  (a : OrthogonalChart o k T)
  (w : B →ₐ[ℂ] End ℂ (Poly (Fin m × Fin (n/2))))
include hu a

theorem row_highest (s : Symplectic Q n) (hn : Even n)
    (h : ∀ X : matrixLie P, ∃ Y ∈ H.g, t.RowAction Y X.val ∧
      w (k X) = Quantization.quantize H (letters (t.phase o s hn)) Y) :
    Highest T (shift m (m/2) u) ((test u r c).comp w.toLinearMap) := by
  refine block_highest (t.phase o s hn) (labels r c) T _ w (parts u)
    (antitone_parts hu) (labels_injective r c) ?_ ?_ ?_
  · intro x
    obtain ⟨X,e,hx⟩ := a.pos x
    obtain ⟨Y,hy,hr,hw⟩ := h X
    exact ⟨Y,hy,e ▸ hw,t.row_positive o s hn r c hr X.prop hx⟩
  · intro x
    obtain ⟨X,e,hx⟩ := a.neg x
    obtain ⟨Y,hy,hr,hw⟩ := h X
    exact ⟨Y,hy,e ▸ hw,t.row_negative o s hn r c hr X.prop hx⟩
  intro x
  obtain ⟨X,e,hx⟩ := a.diag x
  obtain ⟨Y,hy,hr,hw⟩ := h X
  refine ⟨Y,hy,e ▸ hw,_,_,t.row_torus o s hn r c hr hx,?_⟩
  rw [a.evaluate u r x X e,t.row_trace o s hn hr X.prop]
  simp

end TensorChart

end BMSZ.Howe.JointTest
