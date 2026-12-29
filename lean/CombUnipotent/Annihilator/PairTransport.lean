import CombUnipotent.Annihilator.PairRelabel

/-! # Transporting series and block finiteness across pair representatives
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {I J : Type}

/-- Transport the targets of a given series by linear intertwining
isomorphisms. The subspaces and the ambient module stay fixed. -/
theorem Composition.relabel {R : Type} [Ring R] [Algebra ℂ R] {M : Fibre R}
    {X : I → Fibre R} {Y : J → Fibre R} {V : Submodule ℂ M.V} {l : List I}
    (s : Series M X V l) (p : I → J) (h : ∀ i, Equivalent (X i) (Y (p i))) :
    Series M Y V (l.map p) := by
  induction s with
  | nil => exact .nil
  | @add U V l i _ hu f ih =>
    obtain ⟨e, he⟩ := h i
    rw [List.map_append, List.map_singleton]
    refine .add ih hu ⟨f.stable, e.toLinearMap.comp f.q, e.surjective.comp f.surj, ?_, ?_⟩
    · intro v
      exact (map_eq_zero_iff e e.injective).trans (f.kernel v)
    · intro a v
      exact (congrArg e (f.action a v)).trans (he a (f.q v))

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}

namespace RealLabels
variable (X : RealLabels S I) (Y : RealLabels S J)

theorem relabel_series {V : HCModule S} {U : Submodule ℂ V.M.V} {l : List I}
    (h : PairSeries V X.obj U l) : PairSeries V Y.obj U (l.map (X.relabel Y)) := by
  apply PairSeries.joint_iff.mpr
  exact Composition.relabel (PairSeries.joint_iff.mp h) (X.relabel Y)
    (fun i ↦ ((X.obj i).joint_equivalent _).mpr (X.relabel_spec Y i))

theorem transport_finite (h : FiniteReal X) : FiniteReal Y := by
  apply Y.finite_iff.mpr
  constructor
  · intro V
    obtain ⟨l, hl⟩ := h.1 V
    exact ⟨_, X.relabel_series Y hl⟩
  · intro χ
    apply ((h.2.2 χ).image (X.relabel Y)).subset
    intro j hj
    obtain ⟨i, rfl⟩ := (X.relabel Y).surjective j
    exact ⟨i, (X.relabel_character Y i χ).mpr hj, rfl⟩

theorem finite_congr : FiniteReal X ↔ FiniteReal Y :=
  ⟨X.transport_finite Y, Y.transport_finite X⟩

end RealLabels

theorem RealSetting.existence_iff (S : RealSetting F) :
    RealExistence S ↔ FiniteReal S.simpleLabels := by
  constructor
  · rintro ⟨I, X, h⟩
    exact X.transport_finite _ h
  · exact fun h ↦ ⟨_, _, h⟩

end BMSZ.Counting.Continuation.AV
