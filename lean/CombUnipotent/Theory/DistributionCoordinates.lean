import CombUnipotent.Theory.DistributionExpansion
import CombUnipotent.Theory.InductionCharacters

/-! # Derive all ambient coordinates by restriction and independence of HC characters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G H : Type} [Group G] [Group H]
  {X : CharacterSpace G} {T : Tower} {s : Kind} {z : Signs} {I : Type}

def pullExact (f : G →* H) {A B C : Action H} (u : ShortExact A B C) :
    ShortExact (pull f A) (pull f B) (pull f C) where
  i := u.i
  q := u.q
  inc g := u.inc (f g)
  proj g := u.proj (f g)
  closed := u.closed
  openMap := u.openMap
  onto := u.onto
  exactness := u.exactness

/-- Restriction to the subgroup used to read the character.
On the full group one can take the identity. The smooth category
only has to be closed under closed invariant subspaces. -/
structure Reading (T : Tower) (s : Kind) (z : Signs) (X : CharacterSpace G) where
  subgroup : G →* T.G s z
  member : ∀ a ∈ T.cw s z, pull subgroup (T.rep s z a) ∈ X.cw
  closed : ∀ {U V W : Action G}, ShortExact U V W → V ∈ X.cw → U ∈ X.cw
  project : (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ)

namespace Reading
variable (r : Reading T s z X) (b : Block X I)

def trace (Y : Action (T.G s z)) := r.project (X.trace (pull r.subgroup Y))

/-- Coefficients outside the span of the chosen irreducibles are not
canonical. On every finite character expansion they are canonical. -/
def coordinates (hx : X ∈ D.characters G) : CharacterCoordinates T s z I where
  dom := {Y | pull r.subgroup Y ∈ X.cw}
  cw := r.member _
  read Y := b.expand.leftInverse (r.trace Y)
  zero Y hy hz i := by
    have h := (hCharacterAdditive.out X hx).1 (pull r.subgroup Y) hy hz
    simp [trace,h]
  add {U V a} ha u hv := by
    have hu := r.closed (pullExact r.subgroup u) hv
    have h := (hCharacterAdditive.out X hx).2 _ hu _ hv _
      (r.member a ha.1) (pullExact r.subgroup u)
    refine ⟨hu,fun i ↦ ?_⟩
    simp only [trace,h,map_add,add_apply]

theorem coefficient (hx : X ∈ D.characters G) {Y : Action (T.G s z)}
    {w : I →₀ ℂ} (h : r.trace Y = b.expand w) (i : I) :
    (r.coordinates b hx).read Y i = w i := by
  change b.expand.leftInverse (r.trace Y) i = _
  rw [h,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (b.injective hx))]

end Reading
end CharacterSpace

end BMSZ.Theory
