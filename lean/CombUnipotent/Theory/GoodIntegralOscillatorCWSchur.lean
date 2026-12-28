import CombUnipotent.Theory.GoodIntegralOscillatorCWIrreducible

/-! # Schur scalarity from a single compactly reproduced vector -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}

variable (a : Object R A) (m : LiftMultiplicity R) (sa : A.Simple)
include a sa

theorem nonzero_finite : ∃ x : A.V, x ≠ 0 ∧ FiniteOrbit R.native.K.subtype (operators A) x := by
  have := sa.1
  have := a.frechet.poly
  by_contra! h
  let Z : Invariant (operators A) := ⟨⊥,isClosed_singleton,fun g x hx ↦ by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]⟩
  have ht : whole (operators A) ≤ Z :=
    closed_span a.inverse R.native.separates a.accepts _ _ fun x _ hx ↦
      show x = 0 by exact not_not.mp fun hn ↦ h x hn hx
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  exact hx (show x = 0 from ht (show x ∈ (whole (operators A)).val from trivial))

include m in
theorem schur (f : A.V →L[ℂ] A.V) (e : A.Intertwines A f) :
    ∃ z : ℂ, ∀ x, f x = z • x := by
  obtain ⟨x,hx,hk⟩ := nonzero_finite a sa
  obtain ⟨κ,hκ,hκ',h⟩ := reproduced_inverse
    (finite_reproduced R.dk R.native.K.subtype (operators A) x (a.compact x) hk)
  obtain ⟨M,hM,ha⟩ := a.rank m κ hκ hκ'
  let u (n : ℕ) := (f.toLinearMap ^ n) x
  have step (n : ℕ) : u (n+1) = f (u n) := by
    dsimp only [u]
    rw [pow_succ']
    rfl
  have hr (n : ℕ) (L : A.V →L[ℂ] ℂ) :
      L (u n) = ∫ k, κ k * L (A.act (R.native.K.subtype k)⁻¹ (u n)) ∂R.dk := by
    induction n generalizing L with
    | zero => exact h L
    | succ n ih =>
      rw [step]
      have t := ih (L.comp f)
      unfold Theory.Action.Intertwines at e
      simpa only [ContinuousLinearMap.comp_apply,e] using t
  let U := Submodule.span ℂ (Set.range u)
  have := a.dual
  have hu : U ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨w,hw,he⟩ := ha (u n)
    have eq : w = u n := (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun L ↦ (he L).trans (hr n L).symm
    exact eq ▸ hw
  have hv : ∀ v ∈ U, f.toLinearMap v ∈ U := by
    change U ≤ U.comap f.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨n+1,step n⟩
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hu
  have : Nontrivial U :=
    ⟨⟨x,Submodule.subset_span ⟨0,rfl⟩⟩,0,fun h ↦ hx (congrArg Subtype.val h)⟩
  let T := f.toLinearMap.restrict hv
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,he,hn⟩ := hz.exists_hasEigenvector
  let F := f - z • ContinuousLinearMap.id ℂ A.V
  have hF (y) : y ∈ F.ker ↔ f y = z • y := sub_eq_zero
  have hs : Stable A F.ker := by
    intro g y hy
    rw [hF,e,(hF _).mp hy,map_smul]
  have htop : F.ker = ⊤ := (sa.2 F.ker F.isClosed_ker hs).resolve_left (by
    intro hbot
    have hv' : v.val ∈ F.ker := (hF _).mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he))
    rw [hbot] at hv'
    exact hn (Subtype.ext hv'))
  exact ⟨z,fun y ↦ (hF y).mp (htop.symm ▸ Submodule.mem_top)⟩

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
