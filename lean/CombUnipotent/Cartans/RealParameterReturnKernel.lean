import CombUnipotent.Cartans.RealParameterReturn

/-! # Every stabilizer-invariant functional factors through evaluation -/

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

namespace Return

variable (D : Return P φ ν)

theorem extension (f : V →ₗ[ℂ] ℂ) :
    ∃ d : P.U →ₗ[ℂ] ℂ, ∀ x, d (D.pr (P.value D.μ x)) = f x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (P.injective D.regular))
  refine ⟨f ∘ₗ s,fun x ↦ ?_⟩
  rw [D.keeps (P.value D.μ x) ((P.equiv x).property.1 D.μ),LinearMap.comp_apply]
  exact congrArg f (LinearMap.congr_fun hs x)

include D in
theorem kernel (f : V →ₗ[ℂ] ℂ) (hf : ∀ g : H, ∀ y, f (ρ (φ g) y) = f y)
    (x : V) (hx : P.value ν x = 0) : f x = 0 := by
  obtain ⟨d,hd⟩ := D.extension f
  let u := d ∘ₗ D.pr
  let v : L → ℂ := fun β ↦ u (P.value (ν + β) x)
  apply marked_sum (P.equations.weights D.F) v
  · intro β hβ
    rcases D.weight β hβ with hz | ⟨g,hg⟩
    · left
      exact (congrArg d (hz _ ((P.equiv x).property.1 _))).trans (map_zero _)
    · right
      unfold v
      rw [hg,← P.action]
      exact (hd _).trans (hf g x)
  · obtain ⟨β,hβ,he⟩ := D.hit
    refine ⟨β,hβ,?_⟩
    unfold v
    rw [he]
    exact hd _
  · have e := congrArg u (P.recursion D.F ν x)
    rw [hx,map_zero,map_zero,map_multiset_sum,Multiset.map_map] at e
    exact e.symm

include D in
theorem same (f : V →ₗ[ℂ] ℂ) (hf : ∀ g : H, ∀ y, f (ρ (φ g) y) = f y)
    {x y : V} (he : P.value ν x = P.value ν y) : f x = f y := by
  have h := D.kernel f hf (x - y) (by rw [map_sub,he,sub_self])
  rwa [map_sub,sub_eq_zero] at h

end Return

end BMSZ.Counting.Continuation.Wall
