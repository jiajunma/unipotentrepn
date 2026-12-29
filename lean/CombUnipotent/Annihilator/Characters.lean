import CombUnipotent.Annihilator.Central

/-!
# Finite characters and the category inputs to regular evaluation

These assertions concern finite characters, central blocks, composition
series and Verma modules. None quantifies over coherent families.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {M : I → Fibre D.U}

/-- The coefficients of a character, with multiplicity. -/
def weightSum {L : Type} (s : Multiset L) : KGroup L :=
  (s.map (irrBasis L)).sum

/-- Weyl character invariance on the actual multiset of weights. -/
def InvariantCharacters (T : Tensors Q) : Prop :=
  ∀ (w : R.weyl) (f : T.F), (T.weights f).map (Q.linear w) = T.weights f

/-- The distinct orbit sums are virtual characters. The equality takes
place in the group algebra of the lattice, independent of any module. -/
def OrbitCharacters (T : Tensors Q) : Prop :=
  ∀ δ : Q.Q, ∃ (n : ℕ) (F : Fin n → T.F) (a : Fin n → ℂ),
    ∀ s : Finset Q.Q, (∀ β, β ∈ s ↔ ∃ w : R.weyl, Q.linear w δ = β) →
      ∑ i, a i • weightSum (T.weights (F i)) = ∑ β ∈ s, irrBasis Q.Q β

/-- A realization of each Verma module by its cyclic presentation,
a composition series, and the index of its irreducible quotient. -/
structure Standards (R : B.Roots) (Y : HighestLabels B I) where
  obj : B.Weight → Fibre D.U
  generator (ν) : (obj ν).V
  kernel (ν) : PBW.relations (obj ν) (generator ν) = R.relations ν
  cyclic (ν) (v : (obj ν).V) : ∃ u, (obj ν).d u (generator ν) = v
  belongs (ν) : B.Rep (obj ν)
  factors : B.Weight → List I
  series (ν) : Series (obj ν) Y.obj ⊤ (factors ν)
  label : B.Weight → I
  quotient (ν) : R.IsSimpleQuotient ν (Y.obj (label ν))

namespace Standards
variable {Y : HighestLabels B I} (S : Standards R Y)

def verma (ν : B.Weight) : KGroup I := classOf (S.factors ν)

def simple (ν : B.Weight) : KGroup I := irrBasis I (S.label ν)

/-- Highest weight classification, with the central character computed
by the indicated normalized Verma module. -/
def Classification (c : Central R) : Prop :=
  Function.Bijective S.label ∧ ∀ ν, Generalized (c.χ ν) (Y.obj (S.label ν))

/-- Triangularity of the composition matrix within each regular block.
The rank grows as highest weights decrease. -/
def Triangular : Prop :=
  ∀ μ, R.RegularWeight μ → ∃ r : R.weyl → ℕ, ∀ w : R.weyl,
    ∃ l : List I, (S.factors (w.val μ)).Perm (S.label (w.val μ) :: l) ∧
      ∀ i ∈ l, ∃ u : R.weyl, r w < r u ∧ S.label (u.val μ) = i

/-- The character formula for a Verma module tensored with a finite module.
All shifts, including repeated weights, contribute. -/
def TensorIdentity (P : Products T Y.obj) : Prop :=
  ∀ (f : T.F) (ν : B.Weight),
    P.tensor f (S.verma ν) = ((T.weights f).map fun β ↦ S.verma (ν + β.val)).sum

end Standards

/-- The finite length assertion on the enlarged highest weight category. -/
def FiniteHighest (Y : HighestLabels B I) : Prop :=
  (∀ X : Fibre D.U, B.Rep X → ∃ l, Series X Y.obj ⊤ l) ∧
  ∀ X : Fibre D.U, B.Rep X → ∀ l m, Series X Y.obj ⊤ l → Series X Y.obj ⊤ m → l.Perm m

/-- Existence is separate from arguments in a given realization. -/
def HighestExistence (R : B.Roots) : Prop :=
  ∃ (I : Type) (Y : HighestLabels B I), FiniteHighest Y ∧ Nonempty (Standards R Y)

def TensorExistence (Q : R.Lattice) : Prop :=
  ∃ T : Tensors Q, ∀ (I : Type) (Y : HighestLabels B I), FiniteHighest Y →
    ∃ P : Products T Y.obj, P.ModuleLaw

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

/-- External inputs to the passage from characters to shifts. -/
class RootAndCentre (R : B.Roots) : Prop where
  geometry : RootGeometry R
  centre : CentreTheorem R

class FiniteCharacters (T : Tensors Q) : Prop where
  invariance : InvariantCharacters T
  orbits : OrbitCharacters T

class HighestCategory (R : B.Roots) : Prop where
  existence : HighestExistence R
  tensors (Q : R.Lattice) : TensorExistence Q

class HighestCharacters {I : Type} {Y : HighestLabels B I} (S : Standards R Y) : Prop where
  classification (c : Central R) : S.Classification c
  triangular : S.Triangular
  tensor {Q : R.Lattice} {T : Tensors Q} (P : Products T Y.obj) : S.TensorIdentity P

end BMSZ.LocalAssumptions
