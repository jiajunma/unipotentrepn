import CombUnipotent.Analysis.NativeRallisGraphEigen

/-! # A closed graph on equivalent simple actions is a scalar multiple of the isomorphism -/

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


namespace CommonGraph

variable {N : Submodule ℂ (A.V × B.V)} (p : CommonGraph A B N)
    (a : Admitted R A) (b : Admitted R B) (sa : A.Simple) (sb : B.Simple)
include p a b sa sb

theorem scalar_graph (m : Theory.Action.Match A B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y, (x,y) ∈ N ↔ m.f x = c • y := by
  obtain ⟨v,w,c,hv,hn,hc,he⟩ := p.eigenvector a b sb m
  let F := (ContinuousLinearMap.id ℂ A.V).prod (c⁻¹ • m.f)
  let S := N.comap F.toLinearMap
  have hs : IsClosed (S : Set A.V) := p.closed.preimage F.continuous
  have ht : Stable A S := by
    intro g x hx
    change (A.act g x,c⁻¹ • m.f (A.act g x)) ∈ N
    rw [m.intertwines,← map_smul]
    exact p.stable g x (c⁻¹ • m.f x) hx
  have h : S = ⊤ := (sa.2 _ hs ht).resolve_left (by
    intro hb
    have hv' : v ∈ S := by
      change (v,c⁻¹ • m.f v) ∈ N
      rwa [he,inv_smul_smul₀ hc]
    exact hn ((Submodule.mem_bot ℂ).mp (hb ▸ hv')))
  refine ⟨c,hc,fun x y ↦ ?_⟩
  have hx : (x,c⁻¹ • m.f x) ∈ N := show x ∈ S from h.symm ▸ Submodule.mem_top
  constructor
  · intro hy
    have hxy : (0,c⁻¹ • m.f x-y) ∈ N := by
      simpa only [Prod.mk_sub_mk,sub_self] using N.sub_mem hx hy
    rw [← sub_eq_zero.mp (p.snd _ hxy),smul_inv_smul₀ hc]
  intro hxy
  rwa [hxy,inv_smul_smul₀ hc] at hx

theorem both_onto (m : Theory.Action.Match A B) :
    Function.Surjective (left N) ∧ Function.Surjective (right N) := by
  obtain ⟨c,hc,h⟩ := p.scalar_graph a b sa sb m
  constructor
  · intro x
    exact ⟨⟨(x,c⁻¹ • m.f x),(h _ _).mpr (smul_inv_smul₀ hc (m.f x)).symm⟩,rfl⟩
  intro y
  obtain ⟨x,hx⟩ := m.onto (c • y)
  exact ⟨⟨(x,y),(h _ _).mpr hx⟩,rfl⟩

end CommonGraph

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
