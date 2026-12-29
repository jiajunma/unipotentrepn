import CombUnipotent.Analysis.NativeRallisObjectCover
import CombUnipotent.Analysis.NativeRallisSimpleOnto

/-! # Character independence is equivalent to surjectivity on the simple pairs -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke



theorem graphs_of_simple_onto (h : SimpleOnto R) : FullGraphs R := by
  intro A B a b sa sb N p
  obtain ⟨C,hC,f,g,ef,eg,he⟩ := relation_cover a.1 b.1 p
  have c : Object R C := .base C hC
  have hm (z : C.V) : (f z,g z) ∈ N :=
    show (f.prod g) z ∈ (N : Set (A.V × B.V)) from he ▸ Set.mem_range_self z
  obtain ⟨x,y,hxy,hx⟩ := p.nonzero
  have hy : y ≠ 0 := by rintro rfl; exact hx (p.fst _ hxy)
  obtain ⟨z,hz⟩ := show (x,y) ∈ Set.range (f.prod g) from he.symm ▸ hxy
  have hf : f z = x := congrArg Prod.fst hz
  have hg : g z = y := congrArg Prod.snd hz
  constructor
  · intro v
    obtain ⟨w,hw⟩ := onto_simple h c a sa f ef ⟨z,hf ▸ hx⟩ v
    exact ⟨⟨(f w,g w),hm w⟩,hw⟩
  intro v
  obtain ⟨w,hw⟩ := onto_simple h c b sb g eg ⟨z,hg ▸ hy⟩ v
  exact ⟨⟨(f w,g w),hm w⟩,hw⟩

theorem independence_iff_simple_onto :
    (characters R).Independent ↔ SimpleOnto R :=
  independence_iff_fullGraphs.trans ⟨simple_onto_of_graphs,graphs_of_simple_onto⟩

/-- It also suffices to consider nonzero maps from the concrete basic
modules into simple admitted targets. -/
theorem independence_iff_basic_onto :
    (characters R).Independent ↔
      ∀ {A B : Theory.Action R.G}, ModuleOf R (operators A) → Admitted R B → B.Simple →
        ∀ f : A.V →L[ℂ] B.V, A.Intertwines B f → (∃ x, f x ≠ 0) → Function.Surjective f := by
  rw [independence_iff_simple_onto]
  refine ⟨fun h _ _ a ↦ onto_simple h (.base _ a),?_⟩
  intro h A B a b sa sb f e hi
  obtain ⟨C,c,g,eg,hg⟩ := module_cover a.1
  have := sa.1
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  obtain ⟨y,rfl⟩ := hg x
  have he : C.Intertwines B (f.comp g) := fun k v ↦
    (congrArg f (eg k v)).trans (e k (g v))
  have hf := h c b sb (f.comp g) he ⟨y,fun z ↦ hx (hi (z.trans (map_zero f).symm))⟩
  intro v
  obtain ⟨w,hw⟩ := hf v
  exact ⟨g w,hw⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
