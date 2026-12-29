import CombUnipotent.Annihilator.RegularMatch

/-!
# A projective-functor replacement for the use of Casian at a regular point

The same projector is evaluated on both sides. No condition on the support of
any intertwiner, character formula on a real Cartan, or cell conjecture is used.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Representation Wall
open scoped Classical

variable {G H I K V W : Type} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H W} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W} {a : I → K} {D : Verma σ τ}

/-- Three consequences of the module computations. These are proved below
on the actual simple bases. The comparison is only a test for zero. -/
structure Projectives (D : Verma σ τ) (ρ : Representation ℂ G V)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (a : I → K) : Prop where
  block (i) : D.inBlock (c (a i))
  transfer (y i) : D.test ρ c y (b i) = 0 ↔ D.test τ c y (c (a i)) = 0
  positive (y i) : Genuine b (D.test ρ c y (b i))

namespace Projectives

variable (T : Projectives D ρ b c a)

def terms (y : K) (i : I) := Classical.choose (T.positive y i)

theorem formula (y : K) (i : I) :
    D.test ρ c y (b i) = ((T.terms y i).map b).sum :=
  Classical.choose_spec (T.positive y i)

include T

theorem detects (i : I) : D.test ρ c (a i) (b i) ≠ 0 :=
  mt (T.transfer _ _).mp (D.detects c (T.block i))

/-- Each nonzero output coefficient lies in the generated left span. -/
theorem support (f : V →ₗ[ℂ] ℂ) {i : I} {y : K}
    (h : c.repr (D.coefficient ρ f (b i)) y ≠ 0) : reach σ c (a i) y := by
  by_contra hn
  have hz := (T.transfer y i).mpr (D.vanish c (T.block i) hn)
  apply h
  change c.coord y _ = _
  rw [D.coordinate, hz, map_zero]

/-- Restriction to any left-closed set. The choice of the functionals does
not depend on which set of simple highest weights is retained. -/
theorem maps {S : Set K} (closed : ∀ k ∈ S, ∀ y, reach σ c k y → y ∈ S)
    (f : V →ₗ[ℂ] ℂ) : ∀ x ∈ basal b (a ⁻¹' S), D.coefficient ρ f x ∈ basal c S := by
  intro x hx
  change x ∈ Submodule.span ℂ (b '' (a ⁻¹' S)) at hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact (in_basal _ _ _).mpr fun y hy ↦ closed (a i) hi y (T.support f hy)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul t _ _ h => rw [map_smul]; exact Submodule.smul_mem _ t h

/-- The filtration consequence of (4.15) at a regular character.
Here the two maps send a label to the annihilator of its simple. -/
theorem ideal_fibre {L : Type} [Preorder L] (X : I → L) (Y : K → L)
    (e : ∀ i, X i = Y (a i)) (order : ∀ k l, reach σ c k l → Y k ≤ Y l)
    (J : L) (f : V →ₗ[ℂ] ℂ) :
    ∀ x ∈ basal b {i | J ≤ X i}, D.coefficient ρ f x ∈ basal c {y | J ≤ Y y} := by
  have hs : {i | J ≤ X i} = a ⁻¹' {y | J ≤ Y y} := Set.ext fun i ↦ by
    change J ≤ X i ↔ J ≤ Y (a i)
    rw [e]
  rw [hs]
  exact T.maps (fun k h l p ↦ le_trans h (order k l p)) f

end Projectives

end BMSZ.Counting.Continuation.AV
