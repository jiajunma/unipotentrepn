import CombUnipotent.Cartans.RealParameterDerived

/-! # A Cartan summand of the map in Counting Lemma 4.11 -/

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

/-- One choice of Cartan and Borel containing it. The extra highest weight
parameter has the same annihilator after forgetting the Cartan action. -/
structure Summand (P : Chart A ρ) (μ : L) (τ : Representation ℂ G W)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (X : I → Fibre R) (B : K → Fibre R) where
  M : Type
  H : Type
  Y : Type
  [madd : AddCommGroup M]
  [hadd : AddCommGroup H]
  [tensor : AddAction L Y]
  borel : Borel L M H Y K
  [finite : Finite borel.Label]
  U : Type
  [add : AddCommGroup U]
  [mod : Module ℂ U]
  rep : Representation ℂ G U
  target : Chart A rep
  basis : Basis borel.Label ℂ U
  simples : borel.Label → Fibre R
  regular (j : borel.Label) : (simples j).ann = (B j.1).ann
  derived : Casian P target μ b basis X simples
  forget : Forget rep τ basis c borel.orbit Sigma.fst

attribute [instance] Summand.madd Summand.hadd Summand.tensor Summand.finite
  Summand.add Summand.mod

namespace Summand

variable (D : Summand P μ τ b c X B)

def gamma : ρ.IntertwiningMap D.rep := P.lift D.target D.derived.hom

theorem upper {i : I} {j : D.borel.Label} (h : D.basis.repr (D.gamma (b i)) j ≠ 0) :
    (X i).ann ≤ (B j.1).ann := by
  rw [← D.regular]
  exact D.derived.formula_4_15 h

theorem maps {U : Set I} {S : Set K} (h : ∀ i ∈ U, ∀ k, (X i).ann ≤ (B k).ann → k ∈ S)
    (x : V) (hx : x ∈ basal b U) : D.gamma x ∈ basal D.basis (Sigma.fst ⁻¹' S) := by
  change x ∈ Submodule.span ℂ (b '' U) at hx
  induction hx using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,hi,rfl⟩ := hi
    exact (in_basal _ _ _).mpr fun j hj ↦ h i hi j.1 (D.upper hj)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

def copies : Copies D.rep τ := D.borel.lemma_4_9 D.forget

theorem maps_forget {U : Set I} {S : Set K} (h : ∀ i ∈ U, ∀ k, (X i).ann ≤ (B k).ann → k ∈ S)
    (e : D.copies.E) (x : V) (hx : x ∈ basal b U) :
    D.copies.part e (D.gamma x) ∈ basal c S :=
  D.borel.restricted D.forget S e _ (D.maps h x hx)

end Summand

end BMSZ.Counting.Continuation.Wall
