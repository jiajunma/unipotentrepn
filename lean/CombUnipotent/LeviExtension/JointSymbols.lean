import CombUnipotent.LeviExtension.JointPoints

/-! # The unique algebra of joint principal symbols -/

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
  {P : Paths V H I} [Fintype I]

open Module MvPolynomial
attribute [local instance] jointModule joint_tower

/-- The algebra homomorphism defining the module used in the fibre calculation. -/
def symbolAction (V : Type) [AddCommGroup V] [Module ℂ V] (F : Layers S.V E) :
    JointRing S.V V →ₐ[ℂ] End ℂ F.Gr :=
  (Symbol.algebra F.symbol F.commute).comp (project S.V V)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
theorem symbolAction_apply (f : JointRing S.V V) (z : F.Gr) :
    symbolAction V F f z = f • z := rfl

/-- Both kinds of generators act by the principal parts of the actual
infinitesimal operators. -/
def Represents (F : Layers S.V E) (B : Differential P (linearAction p τ))
    (A : JointRing S.V V →ₐ[ℂ] End ℂ F.Gr) : Prop :=
  (∀ a, Principal F (F.act a) (A (X (.inl a)))) ∧
  ∀ b, Principal F (B.act b) (A (X (.inr b)))

variable {B : Differential P (linearAction p τ)}
    {A C : JointRing S.V V →ₐ[ℂ] End ℂ F.Gr}

theorem Represents.unique (h : Represents F B A) (k : Represents F B C) : A = C := by
  have e (u : Coordinate S.V ⊕ Coordinate V) : A (X u) = C (X u) := by
    cases u with
    | inl a => exact (h.1 a).unique (k.1 a)
    | inr b => exact (h.2 b).unique (k.2 b)
  exact MvPolynomial.algHom_ext e

theorem represents [PolynormableSpace ℂ E] [T2Space E]
    (hf : Layers.Good (S.native.paths d.finite) S.native.K.subtype (restriction p τ) F)
    (ht : Invariant (restriction p τ) F) (B : Differential P (linearAction p τ)) :
    Represents F B (symbolAction V F) := by
  constructor
  · intro a
    rw [symbolAction,AlgHom.comp_apply,project_left,Symbol.linear]
    exact first_symbol F a
  intro b
  rw [symbolAction,AlgHom.comp_apply,project_right,map_zero]
  exact zero_symbol (d := d) hf ht B b

end BMSZ.Theory.LeviExtension
