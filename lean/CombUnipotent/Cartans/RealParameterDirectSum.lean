import CombUnipotent.Cartans.RealParameterCasian

/-! # The direct sum of Casian's Euler maps and the forgetful embeddings -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

open RealTorus.Coherent (Coset)
variable {L : Type} [AddCommGroup L] {A : Coset G L}

variable {R : Type} [Ring R] [Algebra ℂ R]
  {P : Chart A ρ} {μ : L} {X : I → Fibre R} {B : K → Fibre R}

/-- Finite Cartan representatives and Cas86 separation on the coefficient
space. No injectivity on coherent families or on cells is assumed. -/
structure Cartans (P : Chart A ρ) (μ : L) (τ : Representation ℂ G W)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (X : I → Fibre R) (B : K → Fibre R) where
  J : Type
  [finite : Finite J]
  summand : J → Summand P μ τ b c X B
  osborne : ∀ x y : P.U, (∀ j, (summand j).derived.hom.map x =
    (summand j).derived.hom.map y) → x = y

attribute [instance] Cartans.finite

namespace Cartans

variable (D : Cartans P μ τ b c X B)

def gamma : V →ₗ[ℂ] ((j : D.J) → (D.summand j).U) :=
  LinearMap.pi fun j ↦ (D.summand j).gamma.toLinearMap

theorem gamma_value (j : D.J) (ν : L) (x : V) :
    (D.summand j).target.value ν (D.gamma x j) =
      (D.summand j).derived.hom.map (P.value ν x) :=
  P.lift_value _ _ _ _

theorem gamma_intertwines (j : D.J) (g : G) (x : V) :
    D.gamma (ρ g x) j = (D.summand j).rep g (D.gamma x j) :=
  (D.summand j).gamma.isIntertwining _ _ g x

theorem lemma_4_11 : Function.Injective D.gamma := by
  intro x y he
  apply P.ext
  intro ν
  apply D.osborne
  intro j
  rw [← D.gamma_value,← D.gamma_value,he]

def powers : Copies ρ τ where
  E := Σ j : D.J, (D.summand j).copies.E
  part e := ((D.summand e.1).copies.part e.2).comp (D.summand e.1).gamma
  separates _ _ he := D.lemma_4_11 (funext fun j ↦
    (D.summand j).copies.separates _ _ fun f ↦ he ⟨j,f⟩)

theorem powers_maps {U : Set I} {S : Set K}
    (h : ∀ i ∈ U, ∀ k, (X i).ann ≤ (B k).ann → k ∈ S)
    (e : D.powers.E) (x : V) (hx : x ∈ basal b U) :
    D.powers.part e x ∈ basal c S :=
  (D.summand e.1).maps_forget h e.2 _ hx

end Cartans

end BMSZ.Counting.Continuation.Wall
