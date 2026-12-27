import CombUnipotent.Cartans.RealMatrixSpAction

/-! # The kernel on all weight lines is precisely the original subgroup -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable [Fintype A] {B : Chart t s r A}

namespace Position
variable (p : Position C H B)

include p in
theorem subgroup : H ≤ Standard.normalizer C H := by
  intro g hg
  obtain ⟨z,hz⟩ := (p.member g).mp hg
  exact ⟨(p.P.transfer_iff g).mp ((B.real_iff hz).mpr z.property),Subgroup.le_normalizer hg⟩

theorem kernel : p.action.ker = H.subgroupOf (Standard.normalizer C H) := by
  apply Subgroup.ext
  intro g
  change p.perm g = 1 ↔ g.val ∈ H
  rw [p.member]
  constructor
  · intro he
    obtain ⟨c,hc⟩ := p.carries g
    rw [he] at hc
    have hz (x : Vec (LinesOf t s r A)) : p.P.transfer g.val x = scales c x := by
      funext i
      exact (Carries.entry hc x i).trans (mul_comm _ _)
    have hg := p.P.transfer_real ((sends_iff _).mpr g.property).real
    exact ⟨⟨c,(B.real_iff hz).mp hg⟩,hz⟩
  · rintro ⟨z,hz⟩
    apply (p.carries g).unique
    refine ⟨z.val,fun i ↦ ⟨left_ne_zero_of_mul_eq_one (z.property.1 i),?_⟩⟩
    exact (hz (letter i)).trans (letter_scale i _)

abbrev Weyl := RealNormalizer C H ⧸ p.action.ker

variable {G : Type} [Group G] (incl : G →* Perm (LinesOf t s r A))

def onto (hi : Function.Injective incl) (h : ∀ e, Allowed B.data e ↔ ∃! g, incl g = e) :
    G ≃* p.action.range := by
  have hs (g : G) : incl g ∈ p.action.range := by
    rw [p.range]
    exact (h _).mpr ⟨g,rfl,fun _ hg ↦ hi hg⟩
  refine MulEquiv.ofBijective (incl.codRestrict p.action.range hs) ⟨?_,?_⟩
  · intro x y he
    exact ((h (incl y)).mp ((p.range _).mp (hs y))).unique (congrArg Subtype.val he) rfl
  · intro x
    obtain ⟨g,hg,_⟩ := (h x.val).mp ((p.range _).mp x.property)
    exact ⟨g,Subtype.ext hg⟩

def quotient (hi : Function.Injective incl)
    (h : ∀ e, Allowed B.data e ↔ ∃! g, incl g = e) : p.Weyl ≃* G :=
  (QuotientGroup.quotientKerEquivRange p.action).trans (p.onto incl hi h).symm

end Position

end BMSZ.Counting.RealMatrix.Standard
