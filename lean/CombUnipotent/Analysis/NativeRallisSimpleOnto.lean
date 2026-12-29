import CombUnipotent.Analysis.NativeRallisDenseSimple
import CombUnipotent.Analysis.NativeRallisGraphCriterion

/-! # Surjectivity on simple pairs suffices for all maps into a simple target -/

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


/-- A topological assertion on simple admitted representations of the
same group. The maps are continuous throughout. -/
def SimpleOnto (R : ClassicalGroup) : Prop :=
  ∀ {A B : Theory.Action R.G}, Admitted R A → Admitted R B → A.Simple → B.Simple →
    ∀ f : A.V →L[ℂ] B.V, A.Intertwines B f → Function.Injective f → Function.Surjective f

theorem simple_onto_of_graphs (h : FullGraphs R) : SimpleOnto R := by
  intro A B a b sa sb f e hi
  let N := f.toLinearMap.graph
  have p : CommonGraph A B N := by
    refine ⟨isClosed_eq continuous_snd (f.continuous.comp continuous_fst),?_,?_,?_,?_⟩
    · intro g x y h
      change y = f x at h
      change B.act g y = f (A.act g x)
      rw [h,e]
    · intro x hx
      exact hi (Eq.trans (Eq.symm hx) (map_zero f).symm)
    · intro y hy
      exact Eq.trans hy (map_zero f)
    have := sa.1
    obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
    exact ⟨x,f x,rfl,hx⟩
  intro y
  obtain ⟨z,hz⟩ := (h a b sa sb N p).2 y
  exact ⟨z.val.1,Eq.trans (Eq.symm z.prop) hz⟩

theorem onto_simple (h : SimpleOnto R) (a : Object R A) (b : Admitted R B) (sb : B.Simple)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (hn : ∃ x, f x ≠ 0) :
    Function.Surjective f := by
  have hs : Stable A f.ker := by
    intro g x hx
    change f (A.act g x) = 0
    rw [e,show f x = 0 from hx,map_zero]
  let C := out A f.ker f.isClosed_ker hs
  let u := f.ker.liftQL f le_rfl
  have c : Object R C := a.quotient _ f.isClosed_ker hs
  have eu : C.Intertwines B u := by
    intro g y
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective y
    exact e g x
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  obtain ⟨x,hx⟩ := hn
  have nc : Nontrivial C.V :=
    ⟨f.ker.mkQ x,0,fun hz ↦ hx ((Submodule.Quotient.mk_eq_zero _).mp hz)⟩
  have ac := admitted_of_injective c b u eu hu
  have sc := DenseInclusion.simple_of_injective ac b u eu hu nc sb
  intro y
  obtain ⟨v,hv⟩ := h ac b sc sb u eu hu y
  obtain ⟨z,rfl⟩ := f.ker.mkQ_surjective v
  exact ⟨z,hv⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
