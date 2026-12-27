import CombUnipotent.Cartans.RealParameterDirectSum

/-! # Counting Proposition 4.10 on the actual restricted representations -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Relation

variable {R G H J I K V W : Type} [Ring R] [Algebra ℂ R] [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : J → G} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {σ : Representation ℂ H W} {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}

open RealTorus.Coherent (Coset)
variable {L : Type} [AddCommGroup L] {A : Coset G L}

def right (σ : Representation ℂ H W) (τ : Representation ℂ G W) (c : Basis K ℂ W)
    (k : K) : Set K := {l | both σ τ c k l}

theorem right_stable (k : K) (g : G) :
    ∀ x ∈ basal c (right σ τ c k), τ g x ∈ basal c (right σ τ c k) :=
  basis_stable fun _ hi _ h ↦ ReflTransGen.tail hi (Or.inr ⟨g,h⟩)

def highest (σ : Representation ℂ H W) (τ : Representation ℂ G W) (c : Basis K ℂ W) (k : K) :=
  τ.subrepresentation (basal c (right σ τ c k)) (right_stable k)

/-- The data used for comparing a real group with highest weight modules.
The regular point μ for Casian need not be a regular point used in a wall formula. -/
structure Comparison (R : Type) [Ring R] [Algebra ℂ R] (A : Coset G L) (r : J → G)
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W) (τ : Representation ℂ G W)
    (a : I → K) (b : Basis I ℂ V) (c : Basis K ℂ W) where
  walls : System R r ρ τ a b c
  primitive : walls.PrimitiveOrder σ
  P : Chart A ρ
  μ : L
  X : I → Fibre R
  B : K → Fibre R
  regular (i : I) : (X i).ann = (B (a i)).ann
  order (k l : K) : (B k).ann ≤ (B l).ann ↔ reach σ c k l
  maps : Cartans P μ τ b c X B

namespace Comparison

variable [Finite G] (D : Comparison R A r ρ σ τ a b c)

include D in
theorem stable (k : K) (g : G) : ∀ x ∈ basal b (a ⁻¹' right σ τ c k),
    ρ g x ∈ basal b (a ⁻¹' right σ τ c k) :=
  D.walls.lemma_4_8 (D.walls.both_closed D.primitive k) g

def real (k : K) := ρ.subrepresentation (basal b (a ⁻¹' right σ τ c k)) (D.stable k)

omit [Finite G] in
theorem carries (k : K) (i : I) (hi : i ∈ a ⁻¹' right σ τ c k) (l : K)
    (hle : (D.X i).ann ≤ (D.B l).ann) : l ∈ right σ τ c k := by
  rw [D.regular] at hle
  exact ReflTransGen.trans hi (left_both ((D.order _ _).mp hle))

def prop_4_10 (k : K) : Copies (D.real k) (highest σ τ c k) :=
  D.maps.powers.sub _ _ (D.stable k) (right_stable k) (D.maps.powers_maps (D.carries k))

theorem embedding (k : K) :
    ∃ E : Type, Finite E ∧ ∃ f : (D.real k).IntertwiningMap (Copies.power (highest σ τ c k) E),
      Function.Injective f :=
  ⟨(D.prop_4_10 k).E,inferInstance,(D.prop_4_10 k).embed,(D.prop_4_10 k).injective⟩

end Comparison

end BMSZ.Counting.Continuation.Wall
