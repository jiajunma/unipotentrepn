import CombUnipotent.LeviExtension.Operators

/-! # The extra summand of the infinitesimal action has zero symbol -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {H L : Type} [Group H] [Group L]
  {p : S.G × H →* L} {τ : L →* (E →L[ℂ] E)}

open Analysis.QuotientDual

variable {F : Layers S.V E} {V I : Type} [AddCommGroup V] [Module ℂ V]
  {P : Paths V H I} [PolynormableSpace ℂ E] [T2Space E]
  (hf : Layers.Good (S.native.paths d.finite) S.native.K.subtype (restriction p τ) F)
  (ht : Invariant (restriction p τ) F)
  (B : Differential P (linearAction p τ))

/-- A principal symbol of degree one, tested on the homogeneous
classes of the actual filtration. -/
def Principal {W X : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] (G : Layers W X) (T : Module.End ℂ X)
    (f : Module.End ℂ G.Gr) : Prop :=
  ∀ n (x : G.space n), ∃ h : T x.val ∈ G.space (n+1),
    f (G.term n x) = G.term (n+1) ⟨T x.val,h⟩

theorem Principal.unique {W X : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] {G : Layers W X} {T : Module.End ℂ X}
    {f g : Module.End ℂ G.Gr} (hf : Principal G T f) (hg : Principal G T g) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := G.lower.mkQ_surjective x
  obtain ⟨N,hn⟩ := z.prop.2
  rw [G.expand z N hn,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact (hf n _).choose_spec.trans (hg n _).choose_spec.symm

theorem first_symbol {W X : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] (G : Layers W X) (a : Coordinate W) :
    Principal G (G.act a) (G.symbol a) := by
  intro n x
  refine ⟨G.step a _ _ x.prop,?_⟩
  rw [G.term_act,G.X_smul]

variable [Fintype I]
include hf ht

theorem zero_symbol (a : Coordinate V) :
    Principal F (B.act a) 0 := by
  intro n x
  exact ⟨F.mono (Nat.le_succ n) (derivative_preserves (d := d) hf ht B a n _ x.prop),
    (degree_one_zero (d := d) hf ht B a n x).symm⟩

theorem sum_symbol (a : Coordinate S.V) (b : Coordinate V) :
    Principal F (F.act a + B.act b) (F.symbol a) := by
  intro n x
  obtain ⟨h,e⟩ := first_symbol F a n x
  obtain ⟨k,f⟩ := zero_symbol (d := d) hf ht B b n x
  refine ⟨(F.space _).add_mem h k,?_⟩
  change F.symbol a (F.term n x) = F.term _ (⟨_,h⟩ + ⟨_,k⟩)
  rw [map_add,← f,LinearMap.zero_apply,add_zero,e]

end BMSZ.Theory.LeviExtension
