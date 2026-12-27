import CombUnipotent.Analysis.IntegralTenPrimitive

/-! # The zero-cycle kernel in the proof of Theorem 10.9 -/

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
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {Z : Type*} {ι : Z → R} {χ : Z → ℂ}
variable {D : Directions G R}
variable {K : Type*} [Group K] {i : K →* G} {A : Associated.{u} G} {v w : MarkedCycle}
  {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {xs : DualPart} {P : Paths V G J} {O : OrbitRanks V xs} {I : Set R}
variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {r : G →* (Y →L[ℂ] Y)} {q : X →L[ℂ] Y}

variable [IsTopologicalAddGroup X] [T2Space X] [PolynormableSpace ℂ X]

def zeroSub (t : G →* (X →L[ℂ] X)) : Invariant t :=
  ⟨⊥,isClosed_singleton,by
    intro g x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]⟩

theorem Primitive.no_invisible (h : Primitive A D i ι χ I P O)
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ) (hf : ACC t)
    (M : Invariant t) (hm : A.has (restricted t M.val M.prop.2) 0) :
    M.val = ⊥ := by
  by_contra hn
  have ht : zeroSub t < M := show (⊥ : Submodule ℂ X) < M.val from bot_lt_iff_ne_bot.mpr hn
  obtain ⟨S,_,hs⟩ := maximal_in hf ht
  obtain ⟨c,hc,hc'⟩ := Associated.layer S hm
  have h' := hd.derived.stable
  have he := h.algebraic hc (layer_nonzero M S hs.1) (simple M S hs)
    (hd.subquotient h' M S) (hz.subquotient h' M S)
  exact he.2 (le_antisymm hc' (A.effective hc))

theorem Primitive.injective (h : Primitive A D i ι χ I P O)
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ) (hf : ACC t)
    (ht : A.has t v) (hr : A.has r v)
    (ho : IsOpenMap q) (hq : Function.Surjective q) (e : ∀ g x, q (t g x) = r g (q x)) :
    Function.Injective q :=
  LinearMap.ker_eq_bot.mp (h.no_invisible hd hz hf (kernel e)
    (Associated.kernel_null ht hr ho hq e))

/-- The actual quotient morphism, including its topology and intertwining laws. -/
theorem Primitive.identify (h : Primitive A D i ι χ I P O)
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ) (hf : ACC t)
    (ht : A.has t v) (hr : A.has r v)
    (ho : IsOpenMap q) (hq : Function.Surjective q) (e : ∀ g x, q (t g x) = r g (q x)) :
    ∃ l : X ≃L[ℂ] Y, (∀ x, l x = q x) ∧ ∀ g x, l (t g x) = r g (l x) := by
  let l := LinearEquiv.ofBijective q.toLinearMap ⟨h.injective hd hz hf ht hr ho hq e,hq⟩
  have hl : Continuous l.symm := (ho.isQuotientMap q.continuous hq).continuous_iff.mpr (by
    change Continuous (l.symm ∘ l)
    simp only [Function.comp_def,l.symm_apply_apply]
    exact continuous_id)
  exact ⟨⟨l,q.continuous,hl⟩,fun _ ↦ rfl,e⟩

end InductionStep

end BMSZ.Analysis.SectionTen
