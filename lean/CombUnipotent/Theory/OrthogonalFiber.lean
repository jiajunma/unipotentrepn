import CombUnipotent.Theory.OrthogonalOdd

/-! # The fiber of an SO constituent has at most two elements -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist

namespace Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a b c : T.A}

/-- A common constituent will give an intertwiner on the kernel of
the determinant by inclusion after projection. -/
def Related (u : Position C S s z) (a b : T.A) :=
  ∃ f : Map T s z a b, Even u f ∧ f ≠ 0

theorem comp_nonzero {f : Map T s z a b} {p : Map T s z b c}
    (hf : f ≠ 0) (hp : Function.Injective p) : p.comp f ≠ 0 := by
  intro h
  exact hf (ContinuousLinearMap.ext fun x ↦ hp (show p (f x) = p 0 from
    (DFunLike.congr_fun h x).trans (map_zero _).symm))

theorem no_three (hab : Separated u a b) (hbc : Separated u b c) (hac : Separated u a c)
    (hb : T.Irr s z b) (e : Related u a b) (d : Related u b c) : False := by
  obtain ⟨f,hf,hn⟩ := e
  obtain ⟨p,hp,hm⟩ := d
  have ho := hp.odd hbc
  exact comp_nonzero hn (ho.injective hp hm hb) (hac _ (Odd.comp hf (hf.odd hab) hp ho))

theorem no_fixed (h : Separated u a b) (e : Related u a b) : ¬Central.DetFixed u b := by
  rintro ⟨t,ht⟩
  obtain ⟨f,hf,hn⟩ := e
  have hp : Even u t.toContinuousLinearMap := by
    intro g hg x
    have hh := ht g x
    rw [show Central.det S g = 1 from hg,one_smul] at hh
    exact hh.symm
  have ho : Odd u t.toContinuousLinearMap := by
    intro g hg x
    have hh := ht g x
    rw [show Central.det S g = -1 from hg,neg_smul,one_smul] at hh
    change t (u.action b g x) = -u.action b g (t x)
    rw [hh,neg_neg]
  exact comp_nonzero (p := t.toContinuousLinearMap) hn t.injective
    (h _ (Odd.comp hf (hf.odd h) hp ho))

end Orthogonal

end BMSZ.Theory
