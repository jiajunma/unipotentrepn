import CombUnipotent.Theory.FineStageDescent

/-! # Realize vector compact sections from the normalized outer model -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open InducedUnitary MeasureTheory
open FineSections (toParabolic)
variable {G M : Type} [Group G] [Group M]
    [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    (A : Decomposition Q dk) (X : Action M) (b : Q →* M) (a : Q →* ℂ)
variable {H : Type} [Group H] {U : Action H} {Y : Action G}
    {E : Set (ℝ → K)} {A} (S : Sections A U Y) (c : U.V ≃L[ℂ] X.V)

/-- Formula for the parabolic action in the specified inducing coordinates.
The chosen Levi representatives need not form a homomorphism. -/
def Coordinates : Prop :=
  ∀ q : Q, ∀ x, c (U.act (S.levi q) x) = a q • X.act (b q) (c x)

variable (h : Coordinates X b a S c)

include h in
theorem step_coordinates (q : Q) (x : U.V) :
    c ((Real.sqrt (A.δ q) : ℂ) • U.act (S.levi q) x) = step A X b a q (c x) := by
  rw [map_smul,h,step]

variable [CompactSpace ↥(Q.comap K.subtype)]
    (hδ : Continuous A.δ)

include hδ in
theorem step_compact (u : Q.comap K.subtype) (x : X.V) :
    step A X b a (toParabolic Q K u) x =
      a (toParabolic Q K u) • X.act (b (toParabolic Q K u)) x := by
  let j := toParabolic Q K
  have hc : Continuous (A.δ.comp j) :=
    hδ.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  have ht : A.δ (j u) = 1 :=
    FineExterior.modulus _ (fun v ↦ A.positive (j v)) hc u
  change step A X b a (j u) x = _
  rw [step,ht,Real.sqrt_one,Complex.ofReal_one,one_smul]

/-- The vector compact picture follows from the already used outer
compact realization and a continuous modulus. -/
def vector (h : Coordinates X b a S c) (hδ : Continuous A.δ)
    (he : ∀ d ∈ E, Direction d) (m : SmoothInduction.CompactSections S E) :
    Vector K.subtype (Q.comap K.subtype).subtype (b.comp (toParabolic Q K))
      (a.comp (toParabolic Q K)) X Y where
  eval k := c.toLinearEquiv.toLinearMap.comp (SmoothInduction.value S k).toLinearMap
  separates := by
    intro v w hv
    apply sub_eq_zero.mp
    apply S.separates
    intro k
    rw [map_sub,sub_apply]
    exact sub_eq_zero.mpr (c.injective (hv k))
  translate k x v := congrArg c (S.translate _ _ _)
  covariant u x v := by
    change c (S.realize v ((toParabolic Q K u) * x)) = _
    rw [S.covariance,step_coordinates X b a S c h,step_compact X b a hδ]
    rfl
  directions := E
  valid := he
  extend v hv hu := by
    have hx : ∀ u : Q.comap K.subtype, ∀ k,
        v (u.val*k) = step A X b a (toParabolic Q K u) (v k) := by
      intro u k
      rw [step_compact X b a hδ]
      exact hu u k
    let w := fun g ↦ c.symm (extend A X b a v g)
    have hw : SmoothInduction.Covariant S w := by
      intro q g
      apply c.injective
      rw [step_coordinates X b a S c h]
      dsimp only [w]
      rw [c.apply_symm_apply,c.apply_symm_apply,extend_covariant A X b a hx]
    have hk : (fun k : K ↦ w k) = (c.symm.toContinuousLinearMap ∘ v) := by
      funext k
      exact congrArg c.symm (extend_compact A X b a hx k)
    obtain ⟨y,hy⟩ := m.onto w hw (by rw [hk]; exact hv.comp _)
    refine ⟨y,fun k ↦ ?_⟩
    change c (S.realize y k) = v k
    rw [hy,show w k = c.symm (v k) from congrFun hk k,c.apply_symm_apply]

end BMSZ.Theory.FineStage
