import CombUnipotent.Analysis.NativeRallisCharacterGraph

/-! # A closed invariant graph is preserved by every test operator -/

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


variable {N : Submodule ℂ (A.V × B.V)} (p : CommonGraph A B N)

include p in
theorem CommonGraph.preserves (a : Admitted R A) (b : Admitted R B) (f : tests R)
    {x : A.V} {y : B.V} (h : (x,y) ∈ N) :
    ((evaluation a f).op x,(evaluation b f).op y) ∈ N := by
  have := (a.1.frechet.pair b.1.frechet).poly
  have := p.closed
  have := polynormable_quotient N
  have := Moment.separating (X := (A.V × B.V) ⧸ N)
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let F := L.comp N.mkQL
  let U := F.comp (ContinuousLinearMap.inl ℂ A.V B.V)
  let V := F.comp (ContinuousLinearMap.inr ℂ A.V B.V)
  have he (v : A.V) (w : B.V) : L (N.mkQ (v,w)) = U v + V w := by
    change F (v,w) = F (v,0) + F (0,w)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have hz (g : R.G) : U (A.act g x) + V (B.act g y) = 0 := by
    rw [← he]
    exact (congrArg L ((Submodule.Quotient.mk_eq_zero N).mpr (p.stable g _ _ h))).trans (map_zero L)
  change L (N.mkQ ((evaluation a f).op x,(evaluation b f).op y)) = L 0
  rw [he,(evaluation a f).value x U,(evaluation b f).value y V,map_zero]
  rw [← integral_add ((evaluation a f).integrable x U) ((evaluation b f).integrable y V)]
  simp only [← mul_add,hz,mul_zero,integral_zero]

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
