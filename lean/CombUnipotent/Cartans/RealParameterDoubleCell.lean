import CombUnipotent.Cartans.RealParameterBasal

/-! # The double cell attached to a Harish-Chandra cell -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Relation

variable {R G H J I K V W : Type} [Ring R] [Algebra ℂ R] [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : J → G} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {σ : Representation ℂ H W} {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}

def edge (ρ : Representation ℂ G V) (b : Basis I ℂ V) (i j : I) : Prop :=
  ∃ g, b.repr (ρ g (b i)) j ≠ 0

abbrev reach (ρ : Representation ℂ G V) (b : Basis I ℂ V) := ReflTransGen (edge ρ b)

abbrev both (σ : Representation ℂ H W) (τ : Representation ℂ G W) (c : Basis K ℂ W) :=
  ReflTransGen fun k l ↦ edge σ c k l ∨ edge τ c k l

def cell (ρ : Representation ℂ G V) (b : Basis I ℂ V) (i : I) : Set I :=
  {j | reach ρ b i j ∧ reach ρ b j i}

def double (σ : Representation ℂ H W) (τ : Representation ℂ G W) (c : Basis K ℂ W)
    (k : K) : Set K := {l | both σ τ c k l ∧ both σ τ c l k}

theorem double_eq {k l : K} (h : l ∈ double σ τ c k) :
    double σ τ c l = double σ τ c k :=
  Set.ext fun _ ↦ ⟨fun u ↦ ⟨h.1.trans u.1,u.2.trans h.2⟩,
    fun u ↦ ⟨h.2.trans u.1,u.2.trans h.1⟩⟩

theorem left_both {k l : K} (h : reach σ c k l) : both σ τ c k l :=
  ReflTransGen.mono (fun _ _ ↦ Or.inl) _ _ h

theorem left_double {k : K} : cell σ c k ⊆ double σ τ c k :=
  fun _ h ↦ ⟨left_both h.1,left_both h.2⟩

/-- The span indexed by reachability is the smallest stable basal span. -/
theorem generated (i : I) (g : G) :
    ∀ x ∈ basal b {j | reach ρ b i j}, ρ g x ∈ basal b {j | reach ρ b i j} :=
  basis_stable fun j hj _ he ↦ ReflTransGen.tail (show reach ρ b i j from hj) ⟨g,he⟩

theorem minimal {S : Set I} (h : ∀ g, ∀ x ∈ basal b S, ρ g x ∈ basal b S)
    {i j : I} (hi : i ∈ S) (hj : reach ρ b i j) : j ∈ S := by
  induction hj with
  | refl => exact hi
  | tail _ he ih =>
    obtain ⟨g,hg⟩ := he
    exact (in_basal b S _).mp (h g _ (basic b ih)) _ hg

namespace System

variable (D : System R r ρ τ a b c)

/-- The regular case of BV83a, Proposition 2.9. The left group is the ambient
Weyl group. The right group is the integral Weyl group. -/
def PrimitiveOrder (σ : Representation ℂ H W) : Prop :=
  ∀ j k l, ((D.walls j).B k).ann ≤ ((D.walls j).B l).ann ↔ reach σ c k l

theorem both_closed (h : D.PrimitiveOrder σ) (k : K) : D.Closed {l | both σ τ c k l} := by
  intro j
  constructor
  · intro u hu v hle
    exact ReflTransGen.trans hu (left_both ((h j u v).mp hle))
  · intro u hu v he
    exact ReflTransGen.tail hu (Or.inr ⟨r j,he⟩)

variable [Finite G]

theorem transport (h : D.PrimitiveOrder σ) {i j : I} (p : reach ρ b i j) :
    both σ τ c (a i) (a j) :=
  minimal (D.lemma_4_8 (D.both_closed h (a i))) (show both σ τ c (a i) (a i) from .refl) p

theorem lemma_4_12 (h : D.PrimitiveOrder σ) (i : I) :
    ∃! S : Set K, (∃ k, S = double σ τ c k) ∧
      ∀ j ∈ cell ρ b i, cell σ c (a j) ⊆ S := by
  refine ⟨double σ τ c (a i),⟨⟨_,rfl⟩,?_⟩,?_⟩
  · intro j hj
    have he : a j ∈ double σ τ c (a i) := ⟨D.transport h hj.1,D.transport h hj.2⟩
    rw [← double_eq he]
    exact left_double
  · rintro _ ⟨⟨k,rfl⟩,hs⟩
    exact (double_eq (hs i ⟨.refl,.refl⟩ (show a i ∈ cell σ c (a i) from ⟨.refl,.refl⟩))).symm

end System

end BMSZ.Counting.Continuation.Wall
