import CombUnipotent.Analysis.NativeRallisRange
import CombUnipotent.Analysis.NativeRallisZero
import CombUnipotent.Theory.GoodIntegralCompactParameters
import CombUnipotent.Theory.SiegelSeedExistence
import CombUnipotent.Theory.SiegelCharacterParameter
import CombUnipotent.Analysis.IntegralCycleFamilyWeakDiagrams

/-!
# Simultaneous Rallis quotients on the prescribed blocks

The common embedding, choice of oscillator and determinant twist are fixed
before applying the scalar Howe theorem. In (b) both indices use a single
oscillator, including for the metaplectic intermediate group.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

/-- A choice of the two actual orthogonal blocks. No irreducibility,
functional or distribution character is contained in the data. -/
structure Rows (s : Kind) (xs : DualPart) (q : Signs) (A U R : ClassicalGroup) where
  setup : Setup s xs q
  block : Block.System A U R
  left : A.sig = start setup
  right : U.sig = finish setup

theorem rows_exist {k : ℕ} (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup),
      xs.sum = k ∧ Nonempty (Rows s xs q A U R) := by
  obtain ⟨ys,p,g,hy,⟨B⟩⟩ := all_sizes a r e
  exact ⟨ys,p,_,_,hy,⟨⟨g,B,standardGroup_sig _,standardGroup_sig _⟩⟩⟩

namespace Rows
variable (Z : Rows s xs q A U R)

def index : Cases s xs :=
  Classical.choice (Finset.nonempty_coe_sort.mpr (exists_test (allowed Z.setup)))

def group (i : Cases s xs) : ClassicalGroup := standardGroup (sig Z.setup i)

theorem signature (i : Cases s xs) : (Z.group i).sig = sig Z.setup i := standardGroup_sig _

theorem size (i : Cases s xs) : (Z.group i).sig.dim = xs.sum := by
  rw [Z.signature]
  exact (row Z.setup i).2

theorem appears (i : Cases s xs) :
    Appears (Z.group i).sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) := by
  refine .inl ⟨?_,Z.size i⟩
  rw [Z.left,Z.right,Z.signature]
  exact split Z.setup i

def pair (i : Cases s xs) : SchrödingerPair (Z.group i) A :=
  Classical.choice (schrodinger_exists (standardGroup_cover (sig Z.setup i)) Z.block.source
    (by rw [Z.left,Z.signature]; rfl))

def doubled (i : Cases s xs) : Doubling (Z.pair i) Z.block :=
  (Z.pair i).doubling Z.block (by rw [Z.right,Z.signature]; rfl)

/-- The determinant flag does not enter either oscillator choice. -/
theorem same_pair {i j : Cases s xs} (e : i.val.1 = j.val.1) :
    HEq (Z.doubled i) (Z.doubled j) := by
  rcases i with ⟨⟨a,b⟩,h⟩
  rcases j with ⟨⟨c,d⟩,g⟩
  change a = c at e
  subst c
  rfl

def upper (i : Cases s xs) :=
  ((Z.doubled i).d.scalarPair (Z.doubled i).standard).howePair

variable {L : LocalData} [LocalAssumptions L] (m : ∀ i, Z.upper i ∈ L.howePairs)

/-- Irreducibility is deduced for the diagrams with common block maps. -/
def diagrams : Weak.Diagrams A U R s xs q Z.index where
  source := by rw [Z.left]; rfl
  final := by rw [Z.right]; rfl
  S := Z.group
  kind i := by rw [Z.signature]; rfl
  signs i := by rw [Z.signature]; rfl
  l i := (Z.pair i).dim
  m i := (Z.doubled i).m
  n i := (Z.doubled i).n
  d i := (Z.doubled i).d
  phase i := OscillatorChoice.phases (Z.doubled i).standard
  left i := (Z.doubled i).source.trans (Z.doubled _).source.symm
  right i := (Z.doubled i).target.trans (Z.doubled _).target.symm
  cont := by rw [(Z.doubled _).target]; exact Z.block.cont_ι
  simple i := (Z.doubled i).d.scalar_irreducible (Z.doubled i).standard (Z.appears i) (m i)

def factors : (Z.diagrams m).family.SiegelFactors :=
  let F := (Z.diagrams m).family
  let u := F.coordinates Z.index Z.setup (Submodule.zero_mem _)
  Directional.factors u (SiegelCharacter.ambient_positive Z.setup
    (Submodule.zero_mem _) F Z.index) (SiegelSeed.seed u)

def problem : Family.SiegelProblem where
  A := A
  U := U
  R := R
  s := s
  xs := xs
  q := q
  family := (Z.diagrams m).family
  setup := Z.setup
  supported := ⟨0,Submodule.zero_mem _⟩
  twist _ := rfl
  factors := Z.factors m

theorem fixed_blocks :
    (Z.problem m).family.j = Z.block.j ∧ (Z.problem m).family.ι = Z.block.ι :=
  ⟨(Z.doubled Z.index).source,(Z.doubled Z.index).target⟩

end Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
