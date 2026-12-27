import CombUnipotent.Analysis.StarGenerationTransfer

/-! # The compact finite vectors of the closed image in (7.12)(d) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD Moment StarExact QuotientDual MeasureTheory
open scoped Classical

universe u

variable {V K D I : Type*} [AddCommGroup V] [Module ℂ V]
  [Group K] [Group D] [Fintype I] {P : Paths V D I} {i : K →* D}
  {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {t : D → X →L[ℂ] X} {r : D →* Y →L[ℂ] Y}
  {xs : DualPart} {O : OrbitRanks V xs} {A : WeakAC.{u} D}
  {d : X →L[ℂ] Y}

namespace WeakAC

/-- On a bounded analytic domain one can transport the compact finite
module into a closed subrepresentation of an action already in the domain.
No condition on the closure of the intertwiner's range occurs here. -/
def Restricts (A : WeakAC.{u} D) (i : K →* D) : Prop :=
  ∀ {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {t : D → X →L[ℂ] X} {r : D →* (Y →L[ℂ] Y)} {a b},
    A.has t a → A.has r b →
    ∀ {S : Submodule ℂ Y}, IsClosed (S : Set Y) →
    ∀ (hs : ∀ g y, y ∈ S → r g y ∈ S) {p : X →L[ℂ] S},
    Function.Injective p → (∀ g x, p (t g x) = restricted r S hs g (p x)) →
    (∀ y, FiniteOrbit i (restricted r S hs) y → y ∈ Set.range p) →
    A.has (restricted r S hs) a

/-- The full rank criterion of Section 8.1 suffices. For an assignment
defined only on bounded analytic actions one may instead prove visibility
and transport on compact finite vectors within the domain. -/
structure Filtered (A : WeakAC.{u} D) (P : Paths V D I) (i : K →* D)
    (O : OrbitRanks V xs) : Prop where
  criterion : A.Graded P i O ∨ (A.Visible P i xs ∧ A.Restricts i)
  filtration : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
    {t : D → X →L[ℂ] X} {a}, A.has t a → ∃ F, Layers.Good P i t F

theorem Filtered.visible (h : A.Filtered P i O) : A.Visible P i xs := by
  rcases h.criterion with h | ⟨h,_⟩
  · exact h.visible
  · exact h

variable [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K] [OpensMeasurableSpace K]
  [MeasurableInv K] [ContinuousInv K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {ρ : D → Z →L[ℂ] Z} {M : Pairing Y Z}

private theorem on_closure_of_transfer {a}
    (transfer : ∀ {S : Submodule ℂ Y}, IsClosed (S : Set Y) →
      ∀ (hs : ∀ g y, y ∈ S → r g y ∈ S) [SeparatingDual ℂ S] {p : X →L[ℂ] S},
      Function.Injective p → (∀ g x, p (t g x) = restricted r S hs g (p x)) →
      (∀ y, FiniteOrbit i (restricted r S hs) y → y ∈ Set.range p) →
      A.has (restricted r S hs) a)
    (c : CompactSource dk i r ρ M)
    (hk : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hd : Function.Injective d) (he : ∀ g x, d (t g x) = r g (d x)) :
    ∃ hs : ∀ g y, y ∈ d.range.topologicalClosure → r g y ∈ d.range.topologicalClosure,
      A.has (restricted r d.range.topologicalClosure hs) a := by
  let S := d.range.topologicalClosure
  have hc : IsClosed (S : Set Y) := d.range.isClosed_topologicalClosure
  have hs (g : D) (y : Y) (hy : y ∈ S) : r g y ∈ S := by
    have hm : Set.MapsTo (r g) (Set.range d) (Set.range d) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,he g x⟩
    exact hm.closure (r g).continuous hy
  have : SeparatingDual ℂ S := by
    constructor
    intro y hy
    have := separating (X := Y)
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ)
      (show y.val ≠ 0 from fun hz ↦ hy (Subtype.ext hz))
    exact ⟨L.comp S.subtypeL,hL⟩
  let p := d.codRestrict S fun x ↦ d.range.le_topologicalClosure ⟨x,rfl⟩
  refine ⟨hs,transfer hc hs (p := p)
    (fun _ _ h ↦ hd (congrArg Subtype.val h)) (fun g x ↦ Subtype.ext (he g x)) ?_⟩
  intro y hy
  have hf' : FiniteOrbit i r y.val :=
    FiniteOrbit.map (σ := restricted r S hs) S.subtypeL (fun _ _ ↦ rfl) hy
  have hcont : Continuous fun k ↦ r (i k) y.val := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (c.inverse y.val).comp continuous_inv
  obtain ⟨x,hx⟩ := reproduced_mem_range c.paired c.finite hk c.weak he y.prop
    (reproduced_inverse (finite_reproduced dk i r y.val hcont hf'))
  exact ⟨x,Subtype.ext hx⟩

theorem Graded.on_closure (h : A.Graded P i O)
    {a} (hx : A.has t a) {F} (hf : Layers.Good P i t F) (b : Differential P r)
    (c : CompactSource dk i r ρ M)
    (hk : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hd : Function.Injective d) (he : ∀ g x, d (t g x) = r g (d x)) :
    ∃ hs : ∀ g y, y ∈ d.range.topologicalClosure → r g y ∈ d.range.topologicalClosure,
      A.has (restricted r d.range.topologicalClosure hs) a := by
  apply on_closure_of_transfer _ c hk hd he
  intro S hc hs _ p hp e hfin
  exact h.transfer hx hf (b.subspace hc hs) hp e hfin

theorem Filtered.on_closure (h : A.Filtered P i O)
    {a b} (hx : A.has t a) (hy : A.has r b)
    {F} (hf : Layers.Good P i t F) (B : Differential P r)
    (c : CompactSource dk i r ρ M)
    (hk : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hd : Function.Injective d) (he : ∀ g x, d (t g x) = r g (d x)) :
    ∃ hs : ∀ g y, y ∈ d.range.topologicalClosure → r g y ∈ d.range.topologicalClosure,
      A.has (restricted r d.range.topologicalClosure hs) a := by
  rcases h.criterion with h | ⟨_,h⟩
  · exact h.on_closure hx hf B c hk hd he
  apply on_closure_of_transfer _ c hk hd he
  intro S hc hs _ p hp e hfin
  exact h hx hy hc hs hp e hfin

end WeakAC

end BMSZ.Analysis.SectionTen
