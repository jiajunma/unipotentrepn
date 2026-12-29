import CombUnipotent.AC.RelativeChains

/-! # A universal map from the relative cokernel -/

noncomputable section
namespace BMSZ.AC.Relative
open Module TensorProduct Representation
open scoped TensorProduct

variable {L U G : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup U] [Module ℂ U] [Group G]

variable (T : Operators G L U)

namespace Operators

abbrev Coker := Coinvariants T.coeff ⧸ T.d₁.range

def q : U →ₗ[ℂ] T.Coker := T.d₁.range.mkQ.comp (Coinvariants.mk T.coeff)

theorem onto : Function.Surjective T.q := by
  intro x
  obtain ⟨v,rfl⟩ := T.d₁.range.mkQ_surjective x
  exact Coinvariants.induction_on v fun u ↦ ⟨u,rfl⟩

theorem compact (g : G) (u : U) : T.q (T.coeff g u) = T.q u := by
  simp only [q,LinearMap.comp_apply,Coinvariants.mk_self_apply]

theorem relation (B : L) (u : U) : T.q (T.act B u) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero T.d₁.range).mpr
  exact ⟨Coinvariants.mk T.one (B ⊗ₜ[ℂ] u),rfl⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (p : U →ₗ[ℂ] Y) (hk : ∀ g u, p (T.coeff g u) = p u) (hd : ∀ B u, p (T.act B u) = 0)

def descend (a : ∀ g u, p (T.coeff g u) = p u) (b : ∀ B u, p (T.act B u) = 0) :
    T.Coker →ₗ[ℂ] Y :=
  T.d₁.range.liftQ (Coinvariants.lift T.coeff p fun g ↦ LinearMap.ext (a g)) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    refine Coinvariants.induction_on x fun v ↦ ?_
    rw [T.d₁_mk,Coinvariants.lift_mk]
    induction v using TensorProduct.inductionOn with
    | tmul B u => exact b B u
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add])

theorem descend_apply (u : U) : T.descend p hk hd (T.q u) = p u := rfl

/-- For a competing presentation it suffices to test the generators
against the two quotient maps. -/
def comparison (R : Submodule ℂ U)
    (hk : ∀ g u, R.mkQ (T.coeff g u) = R.mkQ u)
    (hd : ∀ B u, R.mkQ (T.act B u) = 0) (hr : R ≤ T.q.ker) :
    T.Coker ≃ₗ[ℂ] U ⧸ R :=
  LinearEquiv.ofLinearMap (T.descend R.mkQ hk hd) (R.liftQ T.q hr)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨u,rfl⟩ := R.mkQ_surjective y
      rfl)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨u,rfl⟩ := T.onto y
      rfl)

theorem comparison_apply (R : Submodule ℂ U)
    (hk : ∀ g u, R.mkQ (T.coeff g u) = R.mkQ u)
    (hd : ∀ B u, R.mkQ (T.act B u) = 0) (hr : R ≤ T.q.ker) (u : U) :
    T.comparison R hk hd hr (T.q u) = R.mkQ u := rfl

end Operators

end BMSZ.AC.Relative
