import CombUnipotent.Cartans.RealParameterCoherentChart

/-! # The annihilator condition on the Euler characteristic in (4.15) -/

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

/-- The modules obtained in the nonvanishing cohomological degrees, together
with Cas86, Corollary 4.15, and the composition factors at a regular weight. -/
structure Derived (X : Fibre R) (Y : K → Fibre R) where
  degrees : Finset ℕ
  cohomology : ℕ → Fibre R
  kills : ∀ q ∈ degrees, X.ann ≤ (cohomology q).ann
  factors : ℕ → List K
  series : ∀ q ∈ degrees, Series (cohomology q) Y ⊤ (factors q)

namespace Derived

variable {X : Fibre R} {Y : K → Fibre R} (D : Derived X Y)

def euler (v : K → V) : V :=
  ∑ q ∈ D.degrees, ((-1 : ℂ) ^ q) • ((D.factors q).map v).sum

theorem natural (f : V →ₗ[ℂ] W) (v : K → V) :
    f (D.euler v) = D.euler (f ∘ v) := by
  simp only [euler,map_sum,map_smul,map_list_sum,List.map_map]

theorem component (q : ℕ) (hq : q ∈ D.degrees) (k : K) (hk : k ∈ D.factors q) :
    X.ann ≤ (Y k).ann := (D.kills q hq).trans ((D.series q hq).lower k hk)

theorem sum_in {S : Set K} (c : Basis K ℂ W) (l : List K) (h : ∀ k ∈ l, k ∈ S) :
    (l.map c).sum ∈ basal c S := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons]
    exact Submodule.add_mem _ (basic c (h k List.mem_cons_self))
      (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

theorem support (c : Basis K ℂ W) : D.euler c ∈ basal c {k | X.ann ≤ (Y k).ann} :=
  Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ (sum_in c _ (D.component q hq))

end Derived

/-- The Euler homomorphism on the coefficient modules at one fixed Cartan.
The equality is in the target Grothendieck group at μ. -/
structure Casian (P : Chart A ρ) (Q : Chart A τ) (μ : L)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (X : I → Fibre R) (Y : K → Fibre R) where
  hom : P.equations.Morphism Q.equations
  regular : Function.Injective (Q.equations.evaluation μ)
  derived (i : I) : Derived (X i) Y
  value (i : I) : hom.map (P.value μ (b i)) = (derived i).euler (Q.value μ ∘ c)

namespace Casian

variable {P : Chart A ρ} {Q : Chart A τ} {μ : L} {X : I → Fibre R} {Y : K → Fibre R}
  (D : Casian P Q μ b c X Y)

theorem action (i : I) : P.lift Q D.hom (b i) = (D.derived i).euler c := by
  apply Q.injective D.regular
  rw [P.lift_value,D.value,Derived.natural]

theorem formula_4_15 {i : I} {k : K} (h : c.repr (P.lift Q D.hom (b i)) k ≠ 0) :
    (X i).ann ≤ (Y k).ann := by
  rw [D.action] at h
  exact (in_basal c _ _).mp ((D.derived i).support c) k h

end Casian

end BMSZ.Counting.Continuation.Wall
