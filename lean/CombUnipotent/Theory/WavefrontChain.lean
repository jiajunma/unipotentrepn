import CombUnipotent.Theory.WavefrontChainQuotient

/-! # The aligned strict prefixes of an actual registered iteration -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {T : Tower} {C : Charts T} {W : Tensors T} {p : Paint xs}

/-- A strict history with the oscillator normalization of the given
tower at every positive row. The current representation may already
be in a different topological realization of the quotient. -/
def Prefix (W : Tensors T) (C : Charts T) (L : Stages) :
    {ys : DualPart} → (p : Paint ys) → Smooth (L.obj p) → Prop
  | [], p, X => Series p X
  | x :: _, p, X =>
      Series p X ∧ (2 ≤ (L.obj p).sig.dim →
        ∃ (Y : Smooth (L.obj p.tail)) (t : Theta (L.obj p) Y x),
          Prefix W C L p.tail Y ∧ t.Characters p ∧ W.Assigned C t ∧ Equivalent X t.rep)

theorem Prefix.series {X : Smooth (L.obj p)} (h : Prefix W C L p X) : Series p X := by
  cases xs with
  | nil => rwa [Prefix] at h
  | cons x xs => rw [Prefix] at h; exact h.1

theorem Prefix.registered [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (r : RegisteredPlan (W.bind C D) L) (p : Paint xs) :
    Prefix W C L p (r.plan.rep p) := by
  induction xs with
  | nil => erw [Prefix]; exact r.plan.series p
  | cons x xs ih =>
    erw [Prefix]
    refine ⟨r.plan.series p,fun hd ↦ ⟨_,r.plan.next p,ih p.tail,(r.plan.row p).characters,
      Tensors.large r p hd,?_⟩⟩
    rw [r.plan.recursion]
    exact .refl _

/-- Covering data on the chosen stages, available in a group catalog. -/
def Covers (L : Stages) : Prop :=
  ∀ {xs : DualPart} (p : Paint xs), (L.obj p).toClassicalGroup.CoverData

end BMSZ.Theory.WavefrontRow
