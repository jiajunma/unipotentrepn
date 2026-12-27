import CombUnipotent.Analysis.IntegralTenSubquotient

/-! # Marked associated cycles on the category bounded by a fixed orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {r : G →* (Y →L[ℂ] Y)} {q : X →L[ℂ] Y}

theorem kernel_stable (he : ∀ g x, q (t g x) = r g (q x)) :
    ∀ g x, x ∈ q.ker → t g x ∈ q.ker := by
  intro g x hx
  change q x = 0 at hx
  change q (t g x) = 0
  rw [he,hx,map_zero]

def kernel [T2Space Y] (he : ∀ g x, q (t g x) = r g (q x)) : Invariant t :=
  ⟨q.ker,q.isClosed_ker,kernel_stable he⟩

/-- Partial relation on representations bounded by the fixed complex orbit.
An equivariant open surjection from such an object inherits boundedness
on the kernel and on the quotient, with additivity on this sequence. -/
structure Associated (G : Type*) [Group G] where
  has : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X],
    (G →* (X →L[ℂ] X)) → MarkedCycle → Prop
  unique : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {v w}, has t v → has t w → v = w
  effective : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {v}, has t v → 0 ≤ v
  zero : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Subsingleton X] {t : G →* (X →L[ℂ] X)} {v}, has t v → v = 0
  exact : ∀ {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
    {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)} {v}, has t v →
    ∀ q : X →L[ℂ] Y, IsOpenMap q → Function.Surjective q →
    ∀ e : ∀ g x, q (t g x) = r g (q x),
      ∃ a b, has (restricted t q.ker (kernel_stable e)) a ∧ has r b ∧ v = a + b

variable {A : Associated.{u} G} {v w : MarkedCycle}
namespace Associated

theorem nonzero (h : A.has t v) (hv : v ≠ 0) : Nontrivial X := by
  by_contra! e
  exact hv (A.zero h)

variable [IsTopologicalAddGroup X]

theorem layer {M : Invariant t} (S : Invariant t)
    (h : A.has (restricted t M.val M.prop.2) v) :
    ∃ c, A.has (onLayer M S) c ∧ c ≤ v := by
  have := over_closed M S
  have : T2Space (Layer M S) := inferInstanceAs (T2Space (M.val ⧸ over M S))
  obtain ⟨a,b,ha,hb,he⟩ := A.exact (r := onLayer M S) h (over M S).mkQL
    (over M S).isOpenMap_mkQ (over M S).mkQ_surjective (fun _ _ ↦ rfl)
  exact ⟨b,hb,he.symm ▸ le_add_of_nonneg_left (A.effective ha)⟩

theorem kernel_null [T2Space Y] (ht : A.has t v) (hr : A.has r v)
    (ho : IsOpenMap q) (hq : Function.Surjective q) (e : ∀ g x, q (t g x) = r g (q x)) :
    A.has (restricted t (kernel e).val (kernel e).prop.2) 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := A.exact ht q ho hq e
  have hb' := A.unique hr hb
  have hz : a = 0 := add_right_cancel (he.symm.trans (hb'.trans (zero_add b).symm))
  exact hz ▸ ha

end Associated

end InductionStep

end BMSZ.Analysis.SectionTen
