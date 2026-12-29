import CombUnipotent.Analysis.NativeRallisGraphTrace

/-! # A dense injection into a simple action detects simplicity on its source -/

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


namespace DenseInclusion
variable (a : Admitted R A) (b : Admitted R B) (f : A.V →L[ℂ] B.V)
    (e : A.Intertwines B f) (hi : Function.Injective f)
    {N : Submodule ℂ A.V} (hc : IsClosed (N : Set A.V)) (hs : Stable A N)
include a b e hi hc hs

theorem contains_tests (hd : DenseRange (f.comp N.subtypeL)) (φ : tests R) (x : A.V) :
    (evaluation a φ).op x ∈ N := by
  let C := cut A N hs
  let c := sub a hc hs
  let g := f.comp N.subtypeL
  have eg : C.Intertwines B g := fun k v ↦ e k v.val
  let T := evaluation a φ
  let U := evaluation b φ
  let V := evaluation c φ
  let S := V.op.range.map g.toLinearMap
  have : FiniteDimensional ℂ V.op.range := V.finite
  let u : V.op.range →ₗ[ℂ] S := g.toLinearMap.restrict (fun x hx ↦ ⟨x,hx,rfl⟩)
  have hu : Function.Surjective u := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hx⟩,rfl⟩
  have : FiniteDimensional ℂ S := FiniteDimensional.of_surjective u hu
  have hS : IsClosed (S : Set B.V) := S.isClosed_of_finiteDimensional
  have h : U.op (f x) ∈ S := hd.induction_on (f x)
    (p := fun y ↦ U.op y ∈ S) (hS.preimage U.op.continuous)
    fun y ↦ ⟨V.op y,⟨y,rfl⟩,V.intertwines U b.1 g eg y⟩
  obtain ⟨w,_,hw⟩ := h
  have h' : w.val = T.op x := hi (hw.trans (T.intertwines U b.1 f e x).symm)
  exact h' ▸ w.prop

theorem reflects_top (hd : DenseRange (f.comp N.subtypeL)) : N = ⊤ := by
  have ht (x : A.V) : N.mkQ x = 0 := by
    let C := out A N hc hs
    let c := quotient a hc hs
    have eq : A.Intertwines C N.mkQL := fun _ _ ↦ rfl
    by_cases hr : Nonempty R.CoverData
    · apply evaluation_detects (Classical.choice hr) c (N.mkQ x)
      intro φ
      have h := (evaluation a φ).intertwines (evaluation c φ) c.1 N.mkQL eq x
      exact h.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr
        (contains_tests a b f e hi hc hs hd φ x))
    exact (trivial_of_no_cover c.1 hr).elim _ _
  exact top_unique fun x _ ↦ (Submodule.Quotient.mk_eq_zero _).mp (ht x)

omit hc hs in
theorem simple_of_injective (sa : Nontrivial A.V) (sb : B.Simple) : A.Simple := by
  refine ⟨sa,?_⟩
  intro M hm hM
  by_cases h : M = ⊥
  · exact .inl h
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hne : f v ≠ 0 := fun hz ↦ hn (hi (hz.trans (map_zero f).symm))
  have st : Stable B (M.map f.toLinearMap) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨A.act g x,hM g x hx,e g x⟩
  have hd := CommonGraph.dense_of_simple sb (M.map f.toLinearMap) st ⟨v,hv,rfl⟩ hne
  right
  apply reflects_top a b f e hi hm hM
  intro y
  refine closure_mono ?_ (hd y)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

end DenseInclusion

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
