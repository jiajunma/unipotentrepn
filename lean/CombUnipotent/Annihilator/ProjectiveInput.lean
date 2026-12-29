import CombUnipotent.Annihilator.Projector
import CombUnipotent.Annihilator.SingularEvaluation

/-!
# Projected tensors in two central blocks

The input is at the level of individual modules. Each finite tensor
decomposition uses its own multiplicities, and the matrices are independent
of the tensor. No assertion involves coherent families, ideals or cells.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I J : Type} {Y : HighestLabels B I}

/-- Distinct points of the central orbit in the given coset.
The finite set indexes weights, not Weyl elements with repetitions. -/
def Points (lam : B.Weight) (q : Q.Q) (s : Finset Q.Q) : Prop :=
  ∀ z, z ∈ s ↔ ∃ g : Q.stabilizer lam, (Q.action lam).act g q = z

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)

/-- Read one column at a regular dominant point. -/
def TopColumn : Prop :=
  ∀ η, R.RegularWeight η → R.DominantWeight η → ∀ ξ : B.Weight,
    (Z.factors ξ).count (Z.label η) = if ξ = η then 1 else 0

/-- By adjunction these numbers are the multiplicities of the
indecomposable projective summands of the projected tensor. -/
def multiplicity (η : B.Weight) (f : T.F) (a : B.Weight) : ℕ :=
  (P.factors f (Z.label a)).count (Z.label η)

/-- Output classes at the regular character. The matrix idempotents
are lifted from the input central quotient. The displayed sums are
in the specified simple basis, including the full compact action in
the real case. -/
def Splits (lam : B.Weight) (q p : Q.Q) (s : Finset Q.Q) (E : s → MatrixLift D.U)
    {M : J → Fibre D.U} (U : Products T M) : Prop :=
  ∀ j, Generalized (c.χ (lam+q.val)) (M j) →
    ∃ a : s → KGroup J,
      (∀ y, Nonempty ((E y).Value (M j) M (irrBasis J) (a y))) ∧
      ∀ f, Products.project M (c.χ (lam+p.val)) (U.tensor f (irrBasis J j)) =
        ∑ y : s, (Z.multiplicity P (lam+p.val) f (lam+y.val.val) : ℂ) • a y

/-- Bernstein–Gelfand on the full infinitesimal character, specialized
to the adjoints from a dominant character to a regular dominant one. -/
def HighestSplitting : Prop :=
  ∀ (lam : B.Weight) (q p : Q.Q) (s : Finset Q.Q), Points lam q s →
    R.DominantWeight (lam+q.val) →
    R.RegularWeight (lam+p.val) → R.DominantWeight (lam+p.val) →
    ∃ E : s → MatrixLift D.U, Z.Splits P c lam q p s E P

/-- Compatibility with the real pair category, using the very same
lifted matrices as on the highest weight side. -/
def SimultaneousSplitting {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J} (U : RealProducts T X) : Prop :=
  ∀ (lam : B.Weight) (q p : Q.Q) (s : Finset Q.Q), Points lam q s →
    R.DominantWeight (lam+q.val) →
    R.RegularWeight (lam+p.val) → R.DominantWeight (lam+p.val) →
    ∃ E : s → MatrixLift D.U, Z.Splits P c lam q p s E P ∧
      Z.Splits P c lam q p s E U.product

end Standards
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I J : Type} {Y : HighestLabels B I}

class VermaTop (Z : Standards R Y) : Prop where
  top : Z.TopColumn

class ProjectiveHigh (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) : Prop where
  decomposition : Z.HighestSplitting P c

class ProjectiveReal {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}
    (Z : Standards R Y) (P : Products T Y.obj) (U : RealProducts T X) (c : Central R) : Prop where
  simultaneous : Z.SimultaneousSplitting P c U

end BMSZ.LocalAssumptions
