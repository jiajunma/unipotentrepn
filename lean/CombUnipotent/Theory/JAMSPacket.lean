import CombUnipotent.Theory.JAMSAction
import CombUnipotent.Theory.TypeAPacketDeck
import CombUnipotent.Unitary.Infinitesimal
import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.CountingProof.APaperComplex
import CombUnipotent.CountingProof.Relevant
import Mathlib.Analysis.Quaternion

/-! # Special unipotent actions in the ten rows of JAMS Table 2.1 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis Analysis.RootDensity Analysis.SectionTen.InductionStep ClassicalGroup
open Orbit DualPart Matrix InducedUnitary
open scoped ComplexConjugate

/-- The two linear groups are indexed by their ranks over the indicated fields. -/
abbrev RealGL (n : ℕ) := GL (Fin n) ℝ

abbrev QuaternionGL (n : ℕ) := GL (Fin n) (Quaternion ℝ)

abbrev Unitary (cv : Bool) (z : Signs) := ↥(UnitaryFock.Covariant.Signature.group (cv, z))

def realMatrix {n : ℕ} (g : RealGL n) : Mat n := Matrix.of fun i j ↦ (g.val i j : ℂ)

/-- The quaternion a + b j acts by the blocks (a, -b) and (conj b, conj a).
Use complex dimension 2n even when the partition has odd parts. -/
def quaternionMatrix {n : ℕ} (g : QuaternionGL n) : Mat (n + n) :=
  let a : Mat n := Matrix.of fun i j ↦ ⟨(g.val i j).re, (g.val i j).imI⟩
  let b : Mat n := Matrix.of fun i j ↦ ⟨(g.val i j).imJ, (g.val i j).imK⟩
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks a (-b) (b.map conj) (a.map conj))

def unitaryMatrix {cv : Bool} {z : Signs} (g : Unitary cv z) : Mat (z.1 + z.2) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (UnitaryFock.Covariant.Signature.projection _ g)

/-- The full type A string multiset, sorted into a fixed Weyl chamber. -/
def linearValues (xs : DualPart) : List ℤ := (UnitaryLift.parameter xs).sort (· ≥ ·)

/-- All type A partitions are allowed. Packet emptiness is not a restriction on the input. -/
def SpecialA {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (m : G → Mat n)
    (xs : DualPart) (X : Action G) : Prop :=
  Counting.ComplexGroups.Valid .A n xs ∧ X.Simple ∧
    ∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, TypeACW m X d ∧
      Differentiates m X d ∧ Family.Killed (linearValues xs) d

def SpecialUnitary (cv : Bool) (z : Signs) (xs : DualPart) (X : Action (Unitary cv z)) : Prop :=
  SpecialA (unitaryMatrix (cv := cv) (z := z)) xs X ∧
    (TypeAPacket.unitary (MulEquiv.refl (Unitary cv z))).Genuine X

/-- These are the Lie algebras on the real-group side, before taking duals. -/
def family : Kind → Family
  | .B | .D | .Dstar => .orthogonal
  | .C | .M | .Cstar => .symplectic

abbrev BasisAt (s : Signature) := (Fin s.dim → ℂ) ≃ₗ[ℂ] (standardGroup s).V

/-- Normalize the complex bilinear form, independently of the action being tested. -/
def Adapted {s : Signature} (b : BasisAt s) : Prop :=
  ∀ i j, (standardGroup s).space.B (b (Pi.single i 1)) (b (Pi.single j 1)) =
    (family s.kind).gram s.dim i j

def classicalMatrix {s : Signature} (b : BasisAt s) (g : (standardGroup s).G) : Mat s.dim :=
  Matrix.of fun i j ↦
    b.symm (((standardGroup s).native.defining.data.rep g).val (b (Pi.single j 1))) i

/-- The six remaining rows with the original partitions, before parity reduction.
The genuine test is active only for the metaplectic cover. -/
def SpecialClassical (s : Signature) (xs : DualPart) (X : Action (standardGroup s).G) : Prop :=
  DualOrbit xs (Counting.root s.kind) ∧ s.dim = orbitDim xs (Counting.root s.kind) ∧
    CasselmanWallach (standardGroup_cover s) (operators X) ∧ X.Simple ∧
    Genuine (standardGroup s).native.defining (operators X) ∧
    ∃ (b : BasisAt s) (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V),
      Adapted b ∧ Differentiates (classicalMatrix b) X d ∧ Family.Killed (Neutral.values xs) d

/-- Membership in (2.2) on the action itself. The constructors choose only real forms.
There is no list of representatives, registration condition or counting input. -/
inductive Special (xs : DualPart) : {G : Type} → [Group G] → Action G → Prop where
  | real {n : ℕ} {X : Action (RealGL n)} (h : SpecialA realMatrix xs X) : Special xs X
  | quaternion {n : ℕ} {X : Action (QuaternionGL n)} (h : SpecialA quaternionMatrix xs X) :
      Special xs X
  | unitary {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} (h : SpecialUnitary cv z xs X) :
      Special xs X
  | classical {s : Signature} {X : Action (standardGroup s).G} (h : SpecialClassical s xs X) :
      Special xs X

end BMSZ.Theory.Paper.JAMS
