import CombUnipotent.Analysis.NativeRallisProbeGraph

/-! # Equal characters give a common closed graph on the original spaces -/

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


theorem graph_of_trace (a : Admitted R A) (b : Admitted R B)
    (sa : A.Simple) (sb : B.Simple) (h : trace a = trace b) :
    ∃ N, CommonGraph A B N := by
  obtain ⟨φ,nt,u,hu⟩ := shared_probe a b sa sb h
  have : Nontrivial (image b φ) := u.injective.nontrivial
  refine ⟨probeGraph u,probeGraph_closed u,probeGraph_stable u,?_,?_,?_⟩
  · intro x hx
    apply has_probe a φ sa
    intro j g
    apply u.injective
    have he : u (probe a φ j (A.act g x)) = probe b φ j (B.act g 0) := hx j g
    rw [he,map_zero,map_zero,map_zero]
  · intro y hy
    apply has_probe b φ sb
    intro j g
    have he : u (probe a φ j (A.act g 0)) = probe b φ j (B.act g y) := hy j g
    rw [← he,map_zero,map_zero,map_zero]
  obtain ⟨x,hx⟩ := exists_ne (0 : image a φ)
  exact ⟨x.val,(u x).val,fun j g ↦ hu (j,g) x,fun h ↦ hx (Subtype.ext h)⟩

/-- Both maps have dense range without any globalization hypothesis. -/
theorem dense_graph (a : Admitted R A) (b : Admitted R B)
    (sa : A.Simple) (sb : B.Simple) (h : trace a = trace b) :
    ∃ N, CommonGraph A B N ∧ Dense (Prod.fst '' (N : Set (A.V × B.V))) ∧
      Dense (Prod.snd '' (N : Set (A.V × B.V))) := by
  obtain ⟨N,p⟩ := graph_of_trace a b sa sb h
  exact ⟨N,p,p.left_dense sa,p.right_dense sb⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
