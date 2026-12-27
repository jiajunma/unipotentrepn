import CombUnipotent.Analysis.StarGenerationExtension
import CombUnipotent.Analysis.StarGenerationDual
import CombUnipotent.Analysis.IntegralTenSubquotient

/-! # Schwartz generation in a paired admissible representation of finite length -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open SectionTen SectionTen.InductionStep SectionTen.Moment MeasureTheory Topology QuotientDual
open scoped Classical

variable {G K X Y : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [FirstCountableTopology X] [CompleteSpace X] [T2Space X]
  {t : G →* X →L[ℂ] X}
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  {dg : Measure G} [SigmaFinite dg] {w : G → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [SecondCountableTopology K] [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant] {i : K →* G}

def SimpleGeneration (dg : Measure G) (w : G → ℝ) (i : K →* G) (t : G →* X →L[ℂ] X) :=
  ∀ M S : Invariant t, S < M →
    Positive.Irreducible (fun g ↦ (onLayer M S g).toLinearMap) →
    Generated dg (Rapid dg w) (onLayer M S) (FiniteOrbit i (onLayer M S))

include dk in
theorem generated_step (hc : ∀ x, Continuous fun g ↦ t g x)
    (hm : Moderate w t) (hk : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    {M S : Invariant t} (h : S ≤ M)
    (hs : Generated dg (Rapid dg w) (restricted t S.val S.prop.2)
      (FiniteOrbit i (restricted t S.val S.prop.2)))
    (hl : Generated dg (Rapid dg w) (onLayer M S) (FiniteOrbit i (onLayer M S))) :
    Generated dg (Rapid dg w) (restricted t M.val M.prop.2)
      (FiniteOrbit i (restricted t M.val M.prop.2)) := by
  have : CompleteSpace M.val := M.prop.1.isComplete.completeSpace_coe
  have : FirstCountableTopology M.val :=
    TopologicalSpace.firstCountableTopology_induced _ X Subtype.val
  have : IsUniformAddGroup M.val := .comap M.val.toAddSubgroup.subtype
  have := separating (X := M.val)
  have := separating_quotient (over_closed M S)
  let f : S.val →L[ℂ] M.val := S.val.subtypeL.codRestrict _ fun x ↦ h x.prop
  have he : Function.Exact f (over M S).mkQL := by
    intro x
    rw [show (over M S).mkQL x = 0 ↔ x ∈ over M S from Submodule.Quotient.mk_eq_zero _]
    exact ⟨fun hx ↦ ⟨⟨x.val,hx⟩,rfl⟩,fun ⟨y,hy⟩ ↦ hy ▸ y.prop⟩
  have hc' (x : M.val) : Continuous fun g ↦ restricted t M.val M.prop.2 g x :=
    (hc x.val).subtype_mk (fun g ↦ M.prop.2 _ _ x.prop)
  have hk' (x : M.val) : Continuous fun k ↦ restricted t M.val M.prop.2 (i k)⁻¹ x :=
    (hk x.val).subtype_mk (fun k ↦ M.prop.2 _ _ x.prop)
  refine Generated.extension (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) he
    (accepts_rapid hc' (hm.restricted M.prop.2)) ?_ hs hl
  exact fun _ hy ↦ finite_lift (dk := dk) (r := onLayer M S)
    (t := restricted t M.val M.prop.2) hk' (accepts_compact hk')
    (q := (over M S).mkQL) (over M S).mkQ_surjective (fun _ _ ↦ rfl) hy

include dk in
theorem generated_of_simple (hc : ∀ x, Continuous fun g ↦ t g x)
    (hm : Moderate w t) (hk : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : ACC t) (hd : WellFounded ((· < ·) : Invariant t → Invariant t → Prop))
    (hg : SimpleGeneration dg w i t) (M : Invariant t) :
    SchwartzGenerated dg w i (restricted t M.val M.prop.2) := by
  induction M using hd.induction with
  | h M ih =>
    refine ⟨fun x ↦ (hc x.val).subtype_mk fun g ↦ M.prop.2 _ _ x.prop,
      hm.restricted M.prop.2,?_⟩
    by_cases h : M.val = ⊥
    · intro x
      have hx : x.val = 0 := h.le x.prop
      refine ⟨0,Fin.elim0,Fin.elim0,fun j ↦ Fin.elim0 j,fun j ↦ Fin.elim0 j,fun L ↦ ?_⟩
      rw [show x = 0 from Subtype.ext hx,map_zero]
      simp
    let Z : Invariant t := ⟨⊥,by simp,fun g y hy ↦ by
      rw [show y = 0 from hy,map_zero]
      exact Submodule.zero_mem _⟩
    have hZ : Z < M := show ⊥ < M.val from bot_lt_iff_ne_bot.mpr h
    obtain ⟨S,_,hS⟩ := maximal_in ha hZ
    exact generated_step (dk := dk) hc hm hk hS.1.le (ih S hS.1).generate
      (hg M S hS.1 (simple M S hS))

variable [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y] [T2Space K]
  {r : G →* Y →L[ℂ] Y} {M : Pairing X Y}
  {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {P : Paths V G J} {F : Layers V X} {B : Layers V Y}

/-- Both chain conditions come from good filtrations and compact averaging.
Only the irreducible subquotients require an external generation theorem. -/
theorem CompactSource.subrepresentations (c : CompactSource dk i t r M)
    (hc : ∀ x, Continuous fun g ↦ t g x) (hm : Moderate w t)
    (hf : Layers.Good P i t F) (hb : Layers.Good P i r B)
    (hg : SimpleGeneration dg w i t) (S : Submodule ℂ X) (hs : IsClosed (S : Set X))
    (h : ∀ g x, x ∈ S → t g x ∈ S) :
    SchwartzGenerated dg w i (restricted t S h) :=
  generated_of_simple (dk := dk) hc hm c.inverse
    (acc_of_good (dk := dk) hf c.inverse (OpenCell.Kernels.separates_compact K)
      (accepts_compact c.inverse)) (c.artinian_of_good hb) hg ⟨S,hs,h⟩

end BMSZ.Analysis.StarExact
