import CombUnipotent.Annihilator.Adjoint
import CombUnipotent.Annihilator.Quotients

/-! # Primitivity of the annihilator of a simple Harish-Chandra module -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The algebraic part of the primitivity argument for a simple (𝔤,K)-module.
The action of every component on the complex Lie algebra must be inner.
The stability field is only needed on the ideal of a single simple quotient. -/
structure SimpleQuotient (M : Fibre R) (B : Type) [Group B] where
  action : Representation ℂ B M.V
  twist : B → R ≃ₐ[ℂ] R
  compatible (b r v) : action b (M.d r v) = M.d (twist b r) (action b v)
  irreducible (U : Submodule ℂ M.V) :
    (∀ r, ∀ v ∈ U, M.d r v ∈ U) → (∀ b, ∀ v ∈ U, action b v ∈ U) → U = ⊥ ∨ U = ⊤
  Q : Fibre R
  simple : Q.Simple
  q : M.V →ₗ[ℂ] Q.V
  surj : Function.Surjective q
  linear (r v) : q (M.d r v) = Q.d r (q v)
  inner (b) : ∀ r ∈ Q.ann, twist b r ∈ Q.ann

namespace SimpleQuotient

variable {B : Type} [Group B] {M : Fibre R} (T : SimpleQuotient M B)

theorem separates (v : M.V) (hv : ∀ b, T.q (T.action b v) = 0) : v = 0 := by
  let U : Submodule ℂ M.V := ⨅ b, LinearMap.ker (T.q.comp (T.action b))
  have hu (x : M.V) : x ∈ U ↔ ∀ b, T.q (T.action b x) = 0 := by
    simp only [U,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hd : ∀ r, ∀ x ∈ U, M.d r x ∈ U := by
    intro r x hx
    apply (hu _).mpr
    intro b
    rw [T.compatible,T.linear,(hu _).mp hx,map_zero]
  have ha : ∀ b, ∀ x ∈ U, T.action b x ∈ U := by
    intro b x hx
    apply (hu _).mpr
    intro g
    exact (show T.q (T.action g (T.action b x)) = T.q (T.action (g*b) x) by
      rw [map_mul]; rfl).trans ((hu _).mp hx _)
  rcases T.irreducible U hd ha with h|h
  · have := (hu _).mpr hv
    rwa [h,Submodule.mem_bot] at this
  · obtain ⟨z,hz⟩ := @exists_ne _ T.simple.1 (0 : T.Q.V)
    obtain ⟨w,rfl⟩ := T.surj z
    have hw := (hu w).mp (by rw [h]; exact Submodule.mem_top) 1
    rw [map_one] at hw
    exact (hz hw).elim

theorem equal : M.ann = T.Q.ann := by
  apply le_antisymm
  · intro r hr
    apply mem.mpr
    intro x
    obtain ⟨v,rfl⟩ := T.surj x
    rw [← T.linear,mem.mp hr,map_zero]
  · intro r hr
    apply mem.mpr
    intro x
    apply T.separates
    intro b
    rw [T.compatible,T.linear,mem.mp (T.inner b r hr)]

include T in
theorem primitive {χ : TypeAPacket.Character R} (h : TypeAPacket.Over χ M.ann) :
    PrimitiveAt χ M.ann := ⟨h,T.Q,T.simple,T.equal.symm⟩

end SimpleQuotient

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}

/-- Here the inner action hypothesis is used on every component of K. -/
def HCModule.quotient (X : HCModule S) (h : X.Simple)
    (e : SimpleImage X.M) (inner : InnerStability D) :
    SimpleQuotient X.M S.K.G where
  action := X.action
  twist k := F.twist (S.includeK.hom k)
  compatible := X.compatible
  irreducible := h.2
  Q := e.Q
  simple := e.simple
  q := e.q
  surj := e.surj
  linear := e.linear
  inner k := inner _ _ (S.hc.inner (S.includeK.hom k))
    (F.on_gen (S.includeK.hom k)) e.Q.ann

theorem pair_primitive (S : RealSetting F) (quotients : SimpleQuotients D.U)
    (inner : InnerStability D) : HCPrimitive S := by
  intro X h χ hχ
  obtain ⟨e⟩ := quotients X.M h.1 X.generated
  exact (X.quotient h e inner).primitive hχ

/-- All hypotheses on the real form and the compact group occur in S. -/
theorem hcPrimitive (S : RealSetting F) : HCPrimitive S :=
  pair_primitive S (simpleQuotients D.U) D.innerStability

end BMSZ.Counting.Continuation.AV
