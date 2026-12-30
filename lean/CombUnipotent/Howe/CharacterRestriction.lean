import CombUnipotent.Howe.CharacterSeries
import CombUnipotent.Howe.CharacterInduction
import CombUnipotent.Analysis.NativeTwistDual
import CombUnipotent.Theory.GoodTowerTwist

/-! # Characterizing the smooth category on the kernel of a sign -/

noncomputable section
namespace BMSZ.Theory.FineCW
open BMSZ.Analysis.SectionTen.InductionStep ClassicalGroup
open BMSZ.Theory.InducedUnitary BMSZ.Theory.UnitaryLift
open BMSZ.Howe.Scale
open BMSZ.Analysis.Symplectic (UnitaryCharacter)
open CharacterSpace (paired_cw smooth_embedded open_split)

variable {R : ClassicalGroup} {d : R.CoverData}

set_option maxHeartbeats 1100000 in
/-- The induction of a restriction is an open equivariant quotient of
the product with the sign twist. The section works also for trivial sign. -/
theorem induced_restrict (χ : UnitaryCharacter R.G) (sq : ∀ g, χ.val g * χ.val g = 1)
    {X : Action R.G} (a : CasselmanWallach d (operators X)) :
    CasselmanWallach d (operators (induced χ.val (Langlands.pull χ.val.ker.subtype X))) := by
  let δ := χ.val
  let W := WavefrontRow.Incidence.Germs.action
    (paired (operators X) (operators (GoodTower.twist δ X)))
  have w : CasselmanWallach d (operators W) :=
    paired_cw (X := X) (Y := GoodTower.twist δ X) a (a.twist χ)
  let p := ContinuousLinearMap.fst ℂ X.V X.V
  let q := ContinuousLinearMap.snd ℂ X.V X.V
  let T : (X.V × X.V) →L[ℂ] (Index δ → X.V) :=
    ContinuousLinearMap.pi fun c : Index δ ↦
      (operators X (sectionAt δ c)⁻¹).comp (p + c.val • q)
  let D : (Index δ → X.V) →L[ℂ] (Index δ → X.V) :=
    ContinuousLinearMap.pi fun c : Index δ ↦
      (operators X (sectionAt δ c)).comp (ContinuousLinearMap.proj c)
  obtain ⟨S, hS⟩ := two_values_section δ sq X.V
  let J := S.comp D
  have hj : Function.RightInverse J T := by
    intro v
    funext c
    change X.act (sectionAt δ c)⁻¹ ((S (D v)).1 + c.val • (S (D v)).2) = v c
    rw [hS]
    change X.act (sectionAt δ c)⁻¹ (X.act (sectionAt δ c) (v c)) = v c
    have he (g k : R.G) (x : X.V) : X.act g (X.act k x) = X.act (g * k) x := by
      rw [map_mul]
      rfl
    rw [he, inv_mul_cancel, map_one]
    rfl
  apply smooth_quotient (d := d) (X := W) (Y := induced δ (Langlands.pull δ.ker.subtype X)) w
  refine ⟨T, ?_, hj.surjective, open_split T J hj⟩
  intro g z
  funext c
  exact coset_identity δ sq X g c z.1 z.2

/-- Membership can equivalently be checked inside any smooth full action.
In particular a closed invariant subspace need not be stable under the full group. -/
theorem induced_iff_embedded (χ : UnitaryCharacter R.G) (sq : ∀ g, χ.val g * χ.val g = 1)
    (Y : Action χ.val.ker) :
    CasselmanWallach d (operators (induced χ.val Y)) ↔
      ∃ X : Action R.G, CasselmanWallach d (operators X) ∧
        ∃ f : Y.V →L[ℂ] X.V, Y.Intertwines (Langlands.pull χ.val.ker.subtype X) f ∧
          Topology.IsClosedEmbedding f := by
  constructor
  · intro a
    exact ⟨induced χ.val Y, a, includeOrigin χ.val Y, intertwines χ.val Y,
      (left χ.val Y).isClosedEmbedding (readOrigin χ.val Y).continuous
        (includeOrigin χ.val Y).continuous⟩
  rintro ⟨X, a, f, e, k⟩
  obtain ⟨F, he, hk, _⟩ := induced_embedded χ.val (U := Y)
    (V := Langlands.pull χ.val.ker.subtype X) f e k
  exact smooth_embedded (Y := induced χ.val Y) (induced_restrict χ sq a) F he hk

end BMSZ.Theory.FineCW
