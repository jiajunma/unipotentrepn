import CombUnipotent.Analysis.RegularPlaneCoordinatesWitt

/-! # The split orthogonal plane and its finite covers -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane.Witt
open MeasureTheory Real

variable {G : Type*} [Group G] [TopologicalSpace G] (W : Witt G)

theorem finite_zero : {g | W.t g = 0}.Finite := by
  let M : G → Plane → Plane := fun g z ↦ W.ρ g z
  have hm : Function.Injective M := by
    intro x y he
    exact W.faithful (LinearMap.ext (congrFun he))
  let P : Set (Plane → Plane) :=
    {fun z ↦ z, fun z ↦ (-z.1,-z.2), fun z ↦ (z.2,z.1), fun z ↦ (-z.2,-z.1)}
  have hp : P.Finite := by unfold P; simp
  apply (hp.preimage hm.injOn).subset
  intro g hg
  have hs : |W.s g| = 1 := by
    rw [← Real.exp_log (abs_pos.mpr (W.s_ne g)),show log |W.s g| = 0 from hg,Real.exp_zero]
  have he : W.s g = 1 ∨ W.s g = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs
  change M g ∈ P
  rcases W.alternatives g with h|h <;> rcases he with he|he
  · exact Set.mem_insert_iff.mpr (.inl (funext fun z ↦ by simp [M,h,he]))
  · apply Set.mem_insert_of_mem
    apply Set.mem_insert_iff.mpr
    exact .inl (funext fun z ↦ by simp [M,h,he])
  · apply Set.mem_insert_of_mem; apply Set.mem_insert_of_mem
    exact Set.mem_insert_iff.mpr (.inl (funext fun z ↦ by simp [M,h,he]))
  · apply Set.mem_insert_of_mem; apply Set.mem_insert_of_mem; apply Set.mem_insert_of_mem
    exact Set.mem_singleton_iff.mpr (funext fun z ↦ by simp [M,h,he])

theorem continuous : Continuous W.t := by
  have hc : Continuous W.s := (W.action (1,1)).fst
  exact hc.abs.log (fun g ↦ abs_ne_zero.mpr (W.s_ne g))

variable [IsTopologicalGroup G]

theorem proper (S : Set ℝ) (hS : IsCompact S) : IsCompact (W.t ⁻¹' S) := by
  let K := {g | W.t g = 0}
  have he : W.t ⁻¹' S = (fun z : ℝ × G ↦ (W.boost (-z.1))⁻¹ * z.2) '' (S ×ˢ K) := by
    ext x
    constructor
    · intro hx
      refine ⟨(W.t x,W.boost (-(W.t x))*x),⟨hx,?_⟩,inv_mul_cancel_left _ _⟩
      change W.t (W.boost (-(W.t x))*x) = 0
      rw [W.shift,neg_add_cancel]
    · rintro ⟨⟨r,k⟩,⟨hr,hk⟩,rfl⟩
      change W.t ((W.boost (-r))⁻¹*k) ∈ S
      have h := W.shift (-r) ((W.boost (-r))⁻¹*k)
      rw [mul_inv_cancel_left,show W.t k = 0 from hk] at h
      rwa [show W.t ((W.boost (-r))⁻¹*k) = r by linarith]
  rw [he]
  exact (hS.prod W.finite_zero.isCompact).image
    ((W.cont.comp continuous_fst.neg).inv.mul continuous_snd)

def axis : Axis G := ⟨W.t,W.continuous,W.proper,fun r ↦ ⟨W.boost r,W.shift r⟩,W.dist⟩

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
include W

theorem weak [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [dg.IsHaarMeasure] {τ : Action G Q}
    (hτ : ∀ v, Continuous fun g ↦ τ g v) : WeakRegular dg τ :=
  W.axis.weak dg hτ

theorem weak_finite_cover [T2Space G] [BaireSpace G]
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [SigmaCompactSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (p : E →* G) (hs : Function.Surjective p) (hc : Continuous p) [Finite p.ker]
    (de : Measure E) [de.IsHaarMeasure] {τ : Action E Q}
    (hτ : ∀ v, Continuous fun x ↦ τ x v) : WeakRegular de τ :=
  weak_cover de W.axis p hs hc hτ

end BMSZ.Analysis.Positive.RegularPlane.Witt
