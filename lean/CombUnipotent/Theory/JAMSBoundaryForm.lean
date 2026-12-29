import CombUnipotent.Theory.JAMSBoundaryLimit
import CombUnipotent.Theory.JAMSMatchedMode

/-! # A nonzero lower triangular coefficient on the original action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary
open scoped Real

/-- The singular Casimir, two root identities, and one common growth
exponent for each continuous dual vector suffice. No eigenspace or
boundary functional is part of the input. -/
theorem boundary_form {G : Type} [Group G] [TopologicalSpace G] (X : Action G)
    [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V]
    (hn : Nontrivial X.V)
    (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
    (ho : ∀ v, Continuous fun g ↦ X.act g v)
    (k : ℝ → G) (hk : Continuous k) (h0 : k 0 = 1)
    (hm : ∀ t s, k (t + s) = k t * k s) (hp : Function.Periodic k (2 * π))
    (a : ℝ → G) (H K E F : Module.End ℂ X.V)
    (hd : WeakFlow (fun t ↦ operators X (k t)) K)
    (ha : WeakFlow (fun t ↦ operators X (a t)) H)
    (hr : RootIdentities (fun t ↦ operators X (a t)) H K E F)
    (hg : ∀ l : X.V →L[ℂ] ℂ, ∃ c : ℝ, ∀ v,
      ExpBound c (shifted (fun t ↦ operators X (a t)) l v)) :
    ∃ L : X.V →L[ℂ] ℂ, (∃ v, L v ≠ 0) ∧ (∀ v, L (F v) = 0) ∧
      (∀ v, L (H v) = -L v) ∧
      ∀ t v, L (X.act (a t) v) = (Real.exp (-t) : ℂ) * L v := by
  obtain ⟨n, w, l, hl, hw, hv⟩ := matched_mode X hn hc ho k hk h0 hm hp
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc
  have : BaireSpace X.V := OpenCell.frechet_baire X.V
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  let z := (n : ℂ) * Complex.I
  obtain ⟨hw', hl'⟩ := matched_derivative K l z _ hd w hw hv
  exact form_of_mode _ H K E F l z ha hr hl' (hg l) w hw' hl

end BMSZ.Theory.Paper.JAMS.RankTwo
