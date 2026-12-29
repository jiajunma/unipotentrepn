import CombUnipotent.Howe.JointNormalization

/-!
# Reading the two diagonal weights

In the symplectic coordinates the half trace of the oscillator
adds m/2 to every entry. After the two different shifts the
parameters thus have exactly the same initial entries.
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

variable {o : Orthogonal P m} {s : Symplectic Q n}

theorem OrthogonalChart.evaluate
    {k : matrixLie P →ₗ[ℂ] B} {T : Triangle g (m/2)} (a : OrthogonalChart o k T)
    (u : List ℕ) (hu : u.length ≤ m/2) (t : T.torus) (X : matrixLie P) (e : k X = t.val) :
    T.weight (shift m (m/2) u) t - T.rho t =
      ∑ i, (parts u i : ℂ) *
        o.entry X.val (first (Fin.castLE hu i)) (first (Fin.castLE hu i)) := by
  rw [shifted_weight T t _ _ hu,a.rho,add_sub_cancel_right]
  simp only [a.coords t X e]

theorem SymplecticChart.evaluate
    {k : matrixLie Q →ₗ[ℂ] B} {T : Triangle g (n/2)} (a : SymplecticChart s k T)
    (m : ℕ) (u : List ℕ) (hu : u.length ≤ n/2) (t : T.torus) (X : matrixLie Q)
    (e : k X = t.val) :
    T.weight (shift m (n/2) u) t - T.rho t =
      (∑ i, (parts u i : ℂ) *
        s.entry X.val (last (Fin.castLE hu i)) (last (Fin.castLE hu i))) +
      m * (∑ i, s.entry X.val (last i) (last i)) / 2 := by
  rw [shifted_weight T t _ _ hu,a.rho,add_sub_assoc]
  simp only [a.coords t X e]
  rw [← sum_sub_distrib,mul_sum,sum_div]
  congr 1
  apply sum_congr rfl
  intros
  ring

namespace MatrixTriangle
variable {f : Family} {b : Adaptation P m f} {k : matrixLie P →ₗ[ℂ] B} {T : Triangle g (m/2)}
  (a : MatrixTriangle b k T)
include a

theorem pos (x : T.upper) :
    ∃ X, k X = x.val ∧ Upper (b.entry X.val) := by
  obtain ⟨X,h⟩ := show x.val ∈ LinearMap.range k from a.span ▸ T.pos x.prop
  exact ⟨X,h,(a.upper X).mp (h ▸ x.prop)⟩

theorem neg (x : T.lower) :
    ∃ X, k X = x.val ∧ Lower (b.entry X.val) := by
  obtain ⟨X,h⟩ := show x.val ∈ LinearMap.range k from a.span ▸ T.neg x.prop
  exact ⟨X,h,(a.lower X).mp (h ▸ x.prop)⟩

theorem diag (x : T.torus) :
    ∃ X, k X = x.val ∧ Toral (b.entry X.val) := by
  obtain ⟨X,h⟩ := show x.val ∈ LinearMap.range k from a.span ▸ T.diag x.prop
  exact ⟨X,h,(a.torus X).mp (h ▸ x.prop)⟩

end MatrixTriangle

end BMSZ.Howe.JointTest
