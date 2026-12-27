import CombUnipotent.Theory.MixedParameterLinearSigns

/-! # Recovering a painting from unordered signed segments -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open TypeA
variable {xs : DualPart} {hs : xs.SortedGE} {p q : AR (diagram xs hs)}

/-- Unordered segments in the unitary classification of GL over
the reals or quaternions. Indices in the source range over the real
blocks or the quaternionic blocks with positive integral half-size. -/
def factors (a : Bool) (p : A.Paint a (diagram xs hs)) : Fin xs.length → ℕ × Bool := by
  cases a
  · exact fun i ↦ (xs.get i,p.sign i)
  · exact fun i ↦ (xs.get i / 2,false)

theorem permuted (σ : Equiv.Perm (Fin xs.length))
    (h : ∀ i, factors false p i = factors false q (σ i)) : p = q := by
  apply counts_injective
  intro n
  have hn (i : Fin xs.length) : i ∈ negative p n ↔ σ i ∈ negative q n := by
    have e : (xs.get i,p.sign i) = (xs.get (σ i),q.sign (σ i)) := h i
    obtain ⟨r,s⟩ := Prod.mk.inj e
    rw [negative_iff,negative_iff,r,s]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i a ↦ (hn i).mp a)
    (fun _ _ _ _ he ↦ σ.injective he) ?_
  intro i a
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact ⟨j,(hn j).mpr a,rfl⟩

def UniqueFactors (a : Bool) {G : Type} [_root_.Group G]
    (X : A.Paint a (diagram xs hs) → Action G) : Prop :=
  a = false → ∀ p q, Nonempty (Action.Match (X p) (X q)) →
    ∃ σ : Equiv.Perm (Fin xs.length), ∀ i, factors a p i = factors a q (σ i)

theorem UniqueFactors.separate {a : Bool} {G : Type} [_root_.Group G]
    {X : A.Paint a (diagram xs hs) → Action G} (h : UniqueFactors a X)
    (x y : A.Paint a (diagram xs hs)) (e : Nonempty (Action.Match (X x) (X y))) :
    x = y := by
  cases a
  · obtain ⟨σ,hσ⟩ := h rfl x y e
    exact permuted σ hσ
  · exact Subsingleton.elim (α := AH (diagram xs hs)) x y

end Segment

end BMSZ.Theory.MixedParameter
