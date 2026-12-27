import CombUnipotent.Cartans.RealParameterWallRows

/-! # Separating surviving coordinates by translation to a regular block -/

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

variable {H : Type} [Group H] {φ : H →* G} {P : Chart A ρ} {ν : L}

theorem constant_sum {M : Type} (s : Multiset M) (f : M → ℂ) (z : ℂ)
    (h : ∀ m ∈ s, f m = 0 ∨ f m = z) : ∃ n : ℕ, (s.map f).sum = n * z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons m s ih =>
    obtain ⟨n,hn⟩ := ih fun i hi ↦ h i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons,Multiset.sum_cons,hn]
    rcases h m (Multiset.mem_cons_self _ _) with hz | hz
    · exact ⟨n,by rw [hz,zero_add]⟩
    · exact ⟨n+1,by rw [hz,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]⟩

theorem marked_sum {M : Type} (s : Multiset M) (f : M → ℂ) (z : ℂ)
    (h : ∀ m ∈ s, f m = 0 ∨ f m = z) (hit : ∃ m ∈ s, f m = z)
    (hs : (s.map f).sum = 0) : z = 0 := by
  obtain ⟨m,hm,hz⟩ := hit
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hm
  obtain ⟨n,hn⟩ := constant_sum t f z fun i hi ↦ h i (Multiset.mem_cons_of_mem hi)
  rw [Multiset.map_cons,Multiset.sum_cons,hz,hn,← one_add_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by
    exact_mod_cast (show 1 + n ≠ 0 by omega))

/-- A translate to the regular weight μ. Only the extremal weights in the
stabilizer orbit contribute to the projection of this tensor product. -/
structure Return (P : Chart A ρ) (φ : H →* G) (ν : L) where
  μ : L
  regular : Function.Injective (P.equations.evaluation μ)
  F : P.equations.F
  hit : ∃ β ∈ P.equations.weights F, ν + β = μ
  pr : P.U →ₗ[ℂ] P.U
  keeps : ∀ x ∈ P.equations.block μ, pr x = x
  weight : ∀ β ∈ P.equations.weights F,
    (∀ x ∈ P.equations.block (ν + β), pr x = 0) ∨ ∃ g : H, ν + β = A.act (φ g)⁻¹ μ

namespace Chart

theorem action (P : Chart A ρ) (g : G) (μ : L) (x : V) :
    P.value μ (ρ g x) = P.value (A.act g⁻¹ μ) x := by
  rw [P.point,P.point]
  change (P.equiv.toIntertwiningMap (ρ g x)).val μ = _
  rw [P.equiv.toIntertwiningMap.isIntertwining,RealTorus.Coherent.System.continuation_apply]
  rfl

theorem recursion (P : Chart A ρ) (F : P.equations.F) (ν : L) (x : V) :
    P.equations.tensor F (P.value ν x) =
      ((P.equations.weights F).map (fun β ↦ P.value (ν + β) x)).sum :=
  (P.equiv x).property.2 _ _

end Chart

end BMSZ.Counting.Continuation.Wall
