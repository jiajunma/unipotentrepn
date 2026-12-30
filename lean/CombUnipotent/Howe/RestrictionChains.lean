import CombUnipotent.Howe.RestrictionPairs
import CombUnipotent.Theory.GoodTowerTwist

/-! # Closed subrepresentations under restriction to the kernel of a sign

Use a full-group action on pairs. Its first projection is closed by the
smooth closed image theorem. All subspaces of the restricted action enter
the comparison, including those which are not full-group submodules.
-/

noncomputable section

namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic Theory Theory.InducedUnitary Scale
open scoped Classical

namespace Restriction

variable {A : ClassicalGroup} {d : A.CoverData} {X Y : Action A.G}

/-- The projection of a closed invariant relation is a closed subrepresentation
when the source of the projection is smooth moderate and its target is CW. -/
def projected (a : CasselmanWallach d (operators X)) (b : SmoothModerate A (operators Y))
    (L : Invariant (paired (operators X) (operators Y))) : Invariant (operators X) :=
  ⟨L.val.map (LinearMap.fst ℂ X.V Y.V), first_projection_closed a b L, by
    intro g x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨_, L.property.2 g z hz, rfl⟩⟩

/-- The kernel in second-coordinate form, on the second full-group action. -/
def vertical (L : Invariant (paired (operators X) (operators Y))) :
    Invariant (operators Y) :=
  ⟨L.val.comap (LinearMap.inr ℂ X.V Y.V),
    L.property.1.preimage (ContinuousLinearMap.inr ℂ X.V Y.V).continuous, by
      intro g y hy
      have h : (operators X g 0, operators Y g y) ∈ L.val :=
        L.property.2 g (0, y) hy
      rw [map_zero] at h
      exact h⟩

theorem paired_chains (a : CasselmanWallach d (operators X))
    (b : CasselmanWallach d (operators Y)) :
    ACC (paired (operators X) (operators Y)) ∧
      WellFounded ((· < ·) : Invariant (paired (operators X) (operators Y)) → _ → Prop) := by
  refine chains_of_coordinates (projected a b.toSmoothModerate) (vertical (X := X) (Y := Y))
    ?_ a.chains.1 b.chains.1 a.chains.2 b.chains.2
  intro M N h
  have hp : projected a b.toSmoothModerate M ≤ projected a b.toSmoothModerate N :=
    Submodule.map_mono (show M.val ≤ N.val from h.le)
  rcases hp.eq_or_lt with e | lt
  · exact Or.inr ⟨e, strict_coordinates (show M.val < N.val from h) (congrArg Subtype.val e)⟩
  exact Or.inl lt

variable {H : Type} [Group H] (i : H →* A.G)
    (ε : UnitaryCharacter A.G) (hs : ∀ g, ε.val g = 1 ∨ ε.val g = -1)
    (hi : i.range = ε.val.ker) (r : A.G) (hr : ε.val r = -1)

/-- The two coset tests in sum and difference coordinates. -/
def relation (X : Action A.G) (M : Invariant (operators (Langlands.pull i X))) :
    Invariant (paired (operators X) (operators (GoodTower.twist ε.val X))) :=
  let p := ContinuousLinearMap.fst ℂ X.V X.V
  let q := ContinuousLinearMap.snd ℂ X.V X.V
  let t := (operators X r).comp (p - q)
  ⟨M.val.comap (p + q).toLinearMap ⊓ M.val.comap t.toLinearMap,
    (M.property.1.preimage (p + q).continuous).inter (M.property.1.preimage t.continuous),
    fun g z h ↦ sign_pair_stable (operators X) i ε.val hs hi r hr M g z.1 z.2 h.1 h.2⟩

theorem relation_strict (X : Action A.G) :
    StrictMono (relation i ε hs hi r hr X) := by
  intro M N h
  have hle : M.val ≤ N.val := h.le
  refine lt_of_le_not_ge (fun _ hz ↦ ⟨hle hz.1, hle hz.2⟩) ?_
  intro e
  apply h.not_ge
  intro x hx
  have hn : (x, x) ∈ (relation i ε hs hi r hr X N).val :=
    (diagonal_test N.val (operators X r).toLinearMap x).mpr hx
  exact (diagonal_test M.val (operators X r).toLinearMap x).mp (e hn)

end Restriction

open Restriction

/-- Both chain conditions for the pullback to the kernel of a continuous
sign. The covering kernel and the kernel of the parametrization may be nontrivial. -/
theorem restricted_chains {A : ClassicalGroup} {d : A.CoverData} {X : Action A.G}
    (a : CasselmanWallach d (operators X)) {H : Type} [Group H] (i : H →* A.G)
    (ε : A.G →* ℂ) (hc : Continuous ε) (hs : ∀ g, ε g = 1 ∨ ε g = -1)
    (hi : i.range = ε.ker) (r : A.G) (hr : ε r = -1) :
    ACC (operators (Langlands.pull i X)) ∧
      WellFounded ((· < ·) : Invariant (operators (Langlands.pull i X)) → _ → Prop) := by
  let χ : UnitaryCharacter A.G := ⟨ε, hc, fun g ↦ by
    rcases hs g with h | h <;> simp only [h, norm_neg, norm_one]⟩
  have b : CasselmanWallach d (operators (GoodTower.twist χ.val X)) := a.twist χ
  have w := paired_chains a b
  have m := relation_strict i χ hs hi r hr X
  let f := relation i χ hs hi r hr X
  exact ⟨(InvImage.wf f w.1).mono (fun _ _ h ↦ m h),
    (InvImage.wf f w.2).mono (fun _ _ h ↦ m h)⟩

end BMSZ.Howe.SmoothTower
