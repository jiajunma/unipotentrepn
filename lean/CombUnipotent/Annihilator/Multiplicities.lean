import CombUnipotent.Annihilator.VermaFamily

/-!
# Composition numbers before inversion of the Jantzen matrix

All inputs are stated for composition series of individual modules.
The inverse coefficients of coherent families do not occur here.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {I : Type}
  {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

/-- Closure of the root system under the Weyl action. -/
def RootImages : Prop :=
  ∀ (w : R.weyl) (α : R.positive), w.val α.val ∈ R.positive ∨ -w.val α.val ∈ R.positive

/-- The representatives of Counting (3.8). -/
def PositiveRepresentative (lam : B.Weight) (d : R.weyl) : Prop :=
  ∀ α ∈ R.positive, R.integral lam α → d.val α ∈ R.positive

def Representatives : Prop :=
  ∀ (lam : B.Weight) (w : R.weyl), ∃ d : R.weyl,
    R.PositiveRepresentative lam d ∧ ∃ u : R.integralGroup lam, w = d * u.val

/-- Simple integral reflections for which wα is positive. -/
def descents (lam : B.Weight) (w : R.weyl) : Set (R.integralGroup lam) :=
  {s | ∃ α : R.positive, R.simpleIntegral lam α ∧ s.val = R.reflection α ∧ w.val α ∈ R.positive}


section Integral
variable {R} (Q : R.Lattice) (lam : B.Weight)

theorem integral_shift (q : Q.Q) {α : B.Weight} (hα : α ∈ R.positive) :
    R.integral (lam + q.val) α ↔ R.integral lam α := by
  obtain ⟨m,hm⟩ := Q.integral q.prop α hα
  unfold integral
  rw [LinearMap.add_apply,hm]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n-m,by rw [Int.cast_sub,← hn,add_sub_cancel_right]⟩
  · rintro ⟨n,hn⟩
    exact ⟨n+m,by rw [Int.cast_add,hn]⟩

theorem integral_eq (q : Q.Q) : R.integralGroup (lam + q.val) = R.integralGroup lam := by
  unfold integralGroup
  apply congrArg Subgroup.closure
  apply congrArg (Set.image R.reflection)
  ext α
  exact integral_shift Q lam q α.prop

theorem representative_eq (q : Q.Q) (d : R.weyl) :
    R.PositiveRepresentative (lam+q.val) d ↔ R.PositiveRepresentative lam d :=
  ⟨fun h α hα hi ↦ h α hα ((integral_shift Q lam q hα).mpr hi),
    fun h α hα hi ↦ h α hα ((integral_shift Q lam q hα).mp hi)⟩

end Integral

end Flag.Roots

namespace Standards
variable (Z : Standards R Y)

/-- A nonnegative composition multiplicity in either a singular or regular block. -/
def mult (ν : B.Weight) (u v : R.weyl) : ℕ :=
  (Z.factors (u.val ν)).count (Z.label (v.val ν))

/-- The weight-coset consequence of linkage. -/
def Linkage : Prop :=
  ∀ ν μ, Z.label μ ∈ Z.factors ν → μ - ν ∈ R.rootLattice

/-- Translation between regular dominant parameters in one coset,
expressed on the direct composition matrix. -/
def RegularTranslation : Prop :=
  ∀ μ ν, ν - μ ∈ R.weightGroup → R.RegularWeight μ → R.DominantWeight μ →
    R.RegularWeight ν → R.DominantWeight ν → ∀ u v, Z.mult μ u v = Z.mult ν u v

/-- The needed numerical consequence of Soergel's equivalence.
Compare the direct multiplicities, with the simple systems matched
by the positive representative. -/
def BlockComparison : Prop :=
  ∀ ν, R.RegularWeight ν → R.DominantWeight ν →
    ∀ d, R.PositiveRepresentative ν d → ∀ u v : R.integralGroup ν,
      Z.mult ν (d * u.val) (d * v.val) = Z.mult ν u.val v.val

/-- One column of the Verma composition matrix survives translation
to the wall. Only its live lift is used. -/
def WallColumn (Q : R.Lattice) : Prop :=
  ∀ lam (p q : Q.Q), R.RegularWeight (lam+p.val) → R.DominantWeight (lam+p.val) →
    R.DominantWeight (lam+q.val) → ∀ v, Disjoint (R.descents lam v) (Q.wall lam q : Set _) →
      ∀ u, Z.mult (lam+q.val) u v = Z.mult (lam+p.val) u v

/-- The unique antidominant lift in each stabilizer coset. -/
def WallLift (Q : R.Lattice) : Prop :=
  ∀ lam (q : Q.Q), R.DominantWeight (lam+q.val) → ∀ w : R.weyl,
    ∃! v : R.weyl, Disjoint (R.descents lam v) (Q.wall lam q : Set _) ∧
      v.val (lam+q.val) = w.val (lam+q.val)

end Standards

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

class RootImages (R : B.Roots) : Prop where
  images : R.RootImages

class VermaNumbers (Z : Standards R Y) : Prop where
  linkage : Z.Linkage
  translation : Z.RegularTranslation
  comparison : Z.BlockComparison

class WallNumbers (Z : Standards R Y) (Q : R.Lattice) : Prop where
  lifting : Standards.WallLift Q
  column : Z.WallColumn Q

end BMSZ.LocalAssumptions
