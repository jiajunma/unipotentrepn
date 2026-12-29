import CombUnipotent.Howe.JointSymplectic
import CombUnipotent.Howe.JointShift

/-!
# Matrix normalization of a single triangular chart

These conditions refer only to the defining matrix of a single
group. Orthogonal coordinates use the first half. In symplectic
type the second half changes the first coordinates by negative
reversal, which leaves the full invariant center unchanged.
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

structure MatrixTriangle {f : Family} (b : Adaptation P m f)
    (k : matrixLie P →ₗ[ℂ] B) (T : Triangle g (m/2)) : Prop where
  span : g = LinearMap.range k
  upper : ∀ X, k X ∈ T.upper ↔ Upper (b.entry X.val)
  lower : ∀ X, k X ∈ T.lower ↔ Lower (b.entry X.val)
  torus : ∀ X, k X ∈ T.torus ↔ Toral (b.entry X.val)

structure OrthogonalChart (o : Orthogonal P m)
    (k : matrixLie P →ₗ[ℂ] B) (T : Triangle g (m/2))
    : Prop extends MatrixTriangle o k T where
  coords : ∀ (t : T.torus) X, k X = t.val →
    ∀ i, T.coordinates t i = o.entry X.val (JointTest.first i) (JointTest.first i)
  rho : ∀ t, T.rho t = ∑ i, ((m:ℂ)/2 - 1 - i.val) * T.coordinates t i

structure SymplecticChart (s : Symplectic Q n)
    (k : matrixLie Q →ₗ[ℂ] B) (T : Triangle g (n/2))
    : Prop extends MatrixTriangle s k T where
  even : Even n
  coords : ∀ (t : T.torus) X, k X = t.val →
    ∀ i, T.coordinates t i = s.entry X.val (last i) (last i)
  rho : ∀ t, T.rho t = ∑ i, (-1 - (i.val : ℂ)) * T.coordinates t i

theorem orthogonal_rho (i : Fin (m/2)) :
    (Family.orthogonal.twiceRho m i.val : ℂ)/2 = (m:ℂ)/2 - 1 - i.val := by
  simp only [Family.twiceRho]
  push_cast
  ring

theorem symplectic_rho (hn : Even n) (i : Fin (n/2)) :
    -(Family.symplectic.twiceRho n (last i).rev.val : ℂ)/2 = -1 - (i.val : ℂ) := by
  have h : n = 2 * (last i).rev.val + 2 * (i.val + 1) := by
    obtain ⟨a,rfl⟩ := hn
    simp only [Fin.val_rev,last]
    omega
  simp only [Family.twiceRho]
  push_cast
  have he := congrArg (fun a : ℕ ↦ (a:ℂ)) h
  push_cast at he
  linear_combination (-1/2:ℂ) * he

end BMSZ.Howe.JointTest
