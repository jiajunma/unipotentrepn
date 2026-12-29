import CombUnipotent.Theory.JAMSOrbitTests
import CombUnipotent.Theory.JAMSTypeADerivedLaws
import CombUnipotent.Theory.JAMSDeckSigns
import CombUnipotent.Theory.JAMSNativeLength
import CombUnipotent.Theory.JAMSAdaptedExistence
import CombUnipotent.Theory.JAMSAdaptedTest
import CombUnipotent.Theory.JAMSUnitarity
import CombUnipotent.Theory.JAMSTripleParameters

/-! # The invariant ideal criterion on the ten actions of Table 2.1 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.Symplectic.Two BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open DualPart BMSZ.Counting.ComplexGroups

/-- Test the canonical action of the envelope on the original space. The
four concrete charts below supply their own existence and uniqueness proofs. -/
def PaperA {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    (m : G → Mat n) (xs : DualPart) (X : Action G)
    (F : ∀ _ : SmoothA X, ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V,
      Differentiates m X D) : Prop :=
  Valid .A n xs ∧ X.Simple ∧
    ∃ h : SmoothA X,
      BMSZ.Analysis.Symplectic.RadialGrowth.Uniform (height m) (operators X) ∧
      FiniteLength m X (typeADerived (m := m) (X := X) F h) ∧
      orbitIdeal (orbitCharacter (linearChar n (linearValues xs))) ≤
        Annihilator.ideal (typeADerived (m := m) (X := X) F h)

/-- Both unitary rows with the sign of the nonidentity lift of the identity
when the determinant cover is present. -/
def PaperUnitary (cv : Bool) (z : Signs) (xs : DualPart) (X : Action (Unitary cv z)) : Prop :=
  PaperA unitaryMatrix xs X (unitary_differential_exists (X := X)) ∧
    (cv = true → ∃ g : Unitary cv z,
      UnitaryFock.Covariant.Signature.projection (cv,z) g = 1 ∧ g ≠ 1 ∧ ∀ v, X.act g v = -v)

/-- The ideal condition in every normalized basis, with the sign measured on
the cover projection. The smooth representation and its finite length are
those of the given native group. -/
def PaperClassical (s : Signature) (xs : DualPart)
    (X : Action (standardGroup s).G) : Prop :=
  DualOrbit xs (Counting.root s.kind) ∧ s.dim = orbitDim xs (Counting.root s.kind) ∧
    X.Simple ∧
    (s.kind = .M → ∃ g : (standardGroup s).G,
      (standardGroup s).native.cover.proj g = 1 ∧ g ≠ 1 ∧ ∀ v, X.act g v = -v) ∧
    ∃ h : CasselmanWallach (standardGroup_cover s) (operators X),
      ∀ (b : BasisAt s) (hb : Adapted b),
        orbitIdeal (orbitCharacter (classicalChar (family s.kind) s.dim (Neutral.values xs))) ≤
          Annihilator.ideal (classicalDerived hb (X := X) h.toSmoothModerate)

/-- The membership criterion of JAMS (2.2) with the full invariant character
and the unique differential on each row, evaluated on the given action. -/
inductive PaperSpecial (xs : DualPart) : {G : Type} → [Group G] → Action G → Prop where
  | real {n : ℕ} {X : Action (RealGL n)}
      (h : PaperA realMatrix xs X (real_differential_exists (X := X))) : PaperSpecial xs X
  | quaternion {n : ℕ} {X : Action (QuaternionGL n)}
      (h : PaperA quaternionMatrix xs X (quaternion_differential_exists (X := X))) :
      PaperSpecial xs X
  | unitary {cv : Bool} {z : Signs} {X : Action (Unitary cv z)}
      (h : PaperUnitary cv z xs X) : PaperSpecial xs X
  | classical {s : Signature} {X : Action (standardGroup s).G}
      (h : PaperClassical s xs X) : PaperSpecial xs X

end BMSZ.Theory.Paper.JAMS
