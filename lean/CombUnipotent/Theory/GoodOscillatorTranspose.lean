import CombUnipotent.Theory.GoodOscillatorTriangle

/-! # Uniqueness and centrality of the principal antiautomorphism -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.RootDensity
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} (v : Realization S D)

theorem op_scalar (P : Antipode D) (c : ℂ) :
    P.op (algebraMap ℂ B c) = algebraMap ℂ B c := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,P.one]

theorem op_unique (P Q : Antipode D) : P = Q := by
  have he : P.op = Q.op := by
    ext x
    have hx : x ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
    refine Algebra.adjoin_induction (motive := fun y _ ↦ P.op y = Q.op y) ?_ ?_ ?_ ?_ hx
    · intro r hr
      exact (P.negative ⟨r,hr⟩).trans (Q.negative ⟨r,hr⟩).symm
    · intro c
      rw [op_scalar,op_scalar]
    · intro x y _ _ ha hb
      rw [map_add,map_add,ha,hb]
    intro x y _ _ ha hb
    rw [P.product,Q.product,ha,hb]
  cases P
  cases Q
  cases he
  rfl

theorem involutive (P : Antipode D) : Function.Involutive P.op := by
  intro x
  have hx : x ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
  refine Algebra.adjoin_induction (motive := fun y _ ↦ P.op (P.op y) = y) ?_ ?_ ?_ ?_ hx
  · intro r hr
    rw [P.negative ⟨r,hr⟩,map_neg,P.negative ⟨r,hr⟩,neg_neg]
  · intro c
    rw [op_scalar,op_scalar]
  · intro x y _ _ ha hb
    rw [map_add,map_add,ha,hb]
  intro x y _ _ ha hb
  rw [P.product,P.product,ha,hb]

namespace Realization

theorem commute (σ : B ≃ₐ[ℂ] B) (hσ : ∀ x ∈ v.tangent, σ x ∈ v.tangent) (x : B) :
    σ (v.antipode.op x) = v.antipode.op (σ x) := by
  have hx : x ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
  refine Algebra.adjoin_induction (motive := fun y _ ↦ σ (v.antipode.op y) = v.antipode.op (σ y))
    ?_ ?_ ?_ ?_ hx
  · intro r hr
    have h := v.generator_mem ⟨r,hr⟩
    rw [v.skew_tangent h,v.skew_tangent (hσ _ h),map_neg]
  · intro c
    rw [op_scalar,AlgEquiv.commutes,op_scalar]
  · intro x y _ _ ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  intro x y _ _ ha hb
  rw [v.antipode.product,map_mul,map_mul,v.antipode.product,ha,hb]

/-- The full-group center allows extra diagram automorphisms.
For the even orthogonal group these include determinant minus one. -/
structure FullCenter {Z : Type} (C : Center S.sig Z B) where
  extra : Set (B ≃ₐ[ℂ] B)
  preserves : ∀ σ ∈ extra, ∀ x ∈ v.tangent, σ x ∈ v.tangent
  identifies : ∀ x, x ∈ Set.range C.incl ↔
    (∀ y, Commute x y) ∧ ∀ σ ∈ extra, σ x = x

theorem stable {Z : Type} {C : Center S.sig Z B} (H : v.FullCenter C) (z : Z) :
    ∃ z', v.antipode.op (C.incl z) = C.incl z' := by
  obtain ⟨hc,hi⟩ := (H.identifies _).mp (Set.mem_range_self z)
  have hm : v.antipode.op (C.incl z) ∈ Set.range C.incl := by
    apply (H.identifies _).mpr
    constructor
    · intro y
      have he := congrArg v.antipode.op (hc (v.antipode.op y)).eq
      rw [v.antipode.product,v.antipode.product,involutive] at he
      exact he.symm
    intro σ hσ
    rw [v.commute σ (H.preserves _ hσ),hi σ hσ]
  exact ⟨hm.choose,hm.choose_spec.symm⟩

end Realization

end BMSZ.Theory.GoodOscillator
