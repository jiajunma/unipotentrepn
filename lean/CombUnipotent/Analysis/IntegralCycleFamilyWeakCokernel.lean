import CombUnipotent.Analysis.IntegralCycleFamilyWeakMarked

/-! # Equivalence and closed cokernels for the actual marked class -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

open StarExact Topology

variable {G X Y : Type} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)}
  {C : InductionStep.Associated.{0} G} {v w : MarkedCycle}
  {d : X →L[ℂ] Y}

theorem equiv [IsTopologicalAddGroup X] [T2Space Y]
    (h : C.has t v) (h' : C.has r w)
    (e : X ≃L[ℂ] Y) (he : ∀ k x, e (t k x) = r k (e x)) : v = w := by
  obtain ⟨a,b,ha,hb,hv⟩ := C.exact (r := r) h e.toContinuousLinearMap
    e.isOpenMap e.surjective he
  have : Subsingleton e.toContinuousLinearMap.ker := by
    refine ⟨fun x y ↦ Subtype.ext (e.injective ?_)⟩
    exact (LinearMap.mem_ker.mp x.prop).trans (LinearMap.mem_ker.mp y.prop).symm
  rw [hv,C.zero ha,C.unique hb h',zero_add]

variable [IsTopologicalAddGroup Y]

/-- The actual cokernel action is a representation. -/
def cok (he : ∀ g x, d (t g x) = r g (d x)) : G →* (Cokernel d →L[ℂ] Cokernel d) where
  toFun := cokAction (t := ⇑t) (t' := ⇑r) he
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := d.range.mkQ_surjective z
    rw [cokAction_mk,map_one]
    rfl
  map_mul' g k := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := d.range.mkQ_surjective z
    change d.range.mkQ (r (g*k) y) = d.range.mkQ (r g (r k y))
    rw [map_mul]
    rfl

omit [IsTopologicalAddGroup Y] in
/-- Identify the embedded source with the kernel of the quotient map
without choosing a complementary subrepresentation. -/
theorem kernel_equiv (hd : IsClosedEmbedding d) :
    ∃ e : X ≃L[ℂ] d.range.mkQL.ker, ∀ x, (e x).val = d x := by
  let i := d.codRestrict d.range.mkQL.ker fun x ↦
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)
  have hi : Function.Bijective i := by
    refine ⟨fun _ _ h ↦ hd.injective (congrArg Subtype.val h),?_⟩
    intro y
    have hy : y.val ∈ d.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp y.prop)
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  let f := LinearEquiv.ofBijective i.toLinearMap hi
  have hc : Continuous f.symm := by
    apply hd.isEmbedding.continuous_iff.mpr
    have h : d ∘ f.symm = Subtype.val := funext fun z ↦
      congrArg Subtype.val (f.apply_symm_apply z)
    rw [h]
    exact continuous_subtypeVal
  exact ⟨⟨f,i.continuous,hc⟩,fun _ ↦ rfl⟩

theorem cokernel [IsTopologicalAddGroup X] [T2Space Y]
    (h : C.has t v) (h' : C.has r w)
    (hd : IsClosedEmbedding d) (he : ∀ k x, d (t k x) = r k (d x)) :
    C.has (cok he) (w-v) := by
  have : IsClosed (d.range : Set Y) := hd.isClosed_range
  obtain ⟨a,b,ha,hb,hw⟩ := C.exact (r := cok he) h' d.range.mkQL d.range.isOpenMap_mkQ
    d.range.mkQ_surjective (fun _ _ ↦ rfl)
  obtain ⟨e,he'⟩ := kernel_equiv hd
  have hv := equiv h ha e (by
    intro k x
    apply Subtype.ext
    change (e (t k x)).val = r k (e x).val
    rw [he',he',he])
  rwa [hw,hv,add_sub_cancel_left]

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
