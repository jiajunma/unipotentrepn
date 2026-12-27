import CombUnipotent.Theory.InductionCut

/-! # Additivity of the associated cycle for an exact sequence of smooth representatives -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
  {a b c : T.A} {u : Position C S s z}

namespace UnitaryLift.ShortExact
variable {G : Type} [Group G] {U X Y : Action G}
    (e : ShortExact U X Y)

/-- The topological identification with the actual kernel
occurring in exactness of the associated cycle. -/
def toKernel : U.V ≃L[ℂ] LinearMap.ker e.q.toLinearMap := by
  let i := e.i.toLinearMap.codRestrict (LinearMap.ker e.q.toLinearMap)
    (fun x ↦ by rw [e.exactness]; exact ⟨x,rfl⟩)
  have hi : Function.Bijective i := by
    constructor
    · exact fun _ _ h ↦ e.closed.injective (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      rw [e.exactness] at hz
      obtain ⟨x,rfl⟩ := hz
      exact ⟨x,rfl⟩
  let v := LinearEquiv.ofBijective i hi
  refine ⟨v,e.i.continuous.subtype_mk _,?_⟩
  rw [e.closed.isInducing.continuous_iff]
  have he : (e.i ∘ v.symm) = Subtype.val :=
    funext fun x ↦ congrArg Subtype.val (v.apply_symm_apply x)
  change Continuous (e.i ∘ v.symm)
  rw [he]
  exact continuous_subtypeVal

theorem toKernel_val (x : U.V) : (e.toKernel x).val = e.i x := rfl

end UnitaryLift.ShortExact

namespace Position
variable (u : Position C S s z)
  (e : UnitaryLift.ShortExact (T.rep s z a) (T.rep s z b) (T.rep s z c))

theorem subMap (g : S.G) (x : (T.rep s z a).V) :
    e.i (u.action a g x) = u.action b g (e.i x) := e.inc (u.group g) x

theorem quotMap (g : S.G) (x : (T.rep s z b).V) :
    e.q (u.action b g x) = u.action c g (e.q x) := e.proj (u.group g) x

include e in
/-- The same bounded category and cycle operation apply to the
subrepresentation and to the quotient, with their actual actions. -/
theorem cycle_add {v : MarkedCycle} (h : S.cycles.has (u.action b) v) :
    ∃ v₁ v₂, S.cycles.has (u.action a) v₁ ∧ S.cycles.has (u.action c) v₂ ∧
      v = v₁ + v₂ := by
  obtain ⟨l,r,hl,hr,he⟩ :=
    S.cycles.exact (r := u.action c) h e.q e.openMap e.onto (u.quotMap e)
  let t := e.toKernel
  have hm : ∀ g x, t.symm (restricted (u.action b) e.q.ker (kernel_stable (u.quotMap e)) g x) =
      u.action a g (t.symm x) := by
    intro g x
    obtain ⟨x,rfl⟩ := t.surjective x
    rw [t.symm_apply_apply]
    apply t.injective
    rw [t.apply_symm_apply]
    apply Subtype.ext
    exact (u.subMap e g x).symm
  obtain ⟨w,k,hw,hk,h⟩ := S.cycles.exact (r := u.action a) hl t.symm.toContinuousLinearMap
    t.symm.isOpenMap t.symm.surjective hm
  have : Subsingleton (LinearMap.ker t.symm.toContinuousLinearMap.toLinearMap) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr t.symm.injective)
  have hz : w = 0 := S.cycles.zero hw
  rw [hz,zero_add] at h
  exact ⟨k,r,hk,hr,by rw [he,h]⟩

end Position

end BMSZ.Theory
