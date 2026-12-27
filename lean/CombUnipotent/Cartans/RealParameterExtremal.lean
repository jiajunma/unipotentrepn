import CombUnipotent.Cartans.RealParameterDistantOrbit

/-! # Deriving the regular return from extremal weight theory -/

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

/-- Euclidean realization of the weight coset and the classical extremal
weight, regular evaluation and infinitesimal character data. -/
structure Extremal (P : Chart A ρ) (φ : H →* G) (ν : L) where
  E : Type
  [norm : NormedAddCommGroup E]
  [scalar : InnerProductSpace ℝ E]
  Weyl : Type
  [finite : Finite Weyl]
  w : Weyl → E ≃ₗᵢ[ℝ] E
  j : L →+ E
  spans : Submodule.span ℝ (Set.range j) = ⊤
  point : L → E
  inj : Function.Injective point
  add (μ β : L) : point (μ + β) = point μ + j β
  rational : ∃ y : L, ∃ d : ℕ, 0 < d ∧ j y = d • point ν
  fixes (s : Weyl) : w s (point ν) = point ν →
    ∃ g : H, ∀ μ, point (A.act (φ g)⁻¹ μ) = w s (point μ)
  regular (μ : L) : (∀ s, w s (point μ) = point μ → ∀ z, w s z = z) →
    Function.Injective (P.equations.evaluation μ)
  rep : L → P.equations.F
  hit (η : L) : η ∈ P.equations.weights (rep η)
  convex (η : L) : ∀ β ∈ P.equations.weights (rep η),
    j β ∈ convexHull ℝ (Set.range fun s ↦ w s (j η))
  project : L → P.U →ₗ[ℂ] P.U
  keeps (μ : L) : ∀ x ∈ P.equations.block μ, project μ x = x
  kills (μ γ : L) : (¬ ∃ s, w s (point μ) = point γ) →
    ∀ x ∈ P.equations.block γ, project μ x = 0

attribute [instance] Extremal.norm Extremal.scalar Extremal.finite

namespace Extremal

variable (D : Extremal P φ ν)

theorem faithful (s : D.Weyl) (h : ∀ β, D.w s (D.j β) = D.j β) :
    ∀ x, D.w s x = x := by
  have he : (D.w s).toLinearEquiv.toLinearMap = LinearMap.id := by
    apply LinearMap.ext_on D.spans
    rintro _ ⟨β,rfl⟩
    exact h β
  exact fun x ↦ LinearMap.congr_fun he x

theorem bound (η : L) {β : L} (hb : β ∈ P.equations.weights (D.rep η)) :
    ‖D.j β‖ ≤ ‖D.j η‖ := by
  rw [← dist_zero_right (D.j β),← Metric.mem_closedBall]
  refine convexHull_min ?_ (convex_closedBall _ _) (D.convex η β hb)
  rintro _ ⟨s,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (D.w s).norm_map _ |>.le

include D in
theorem exists_return : Nonempty (Return P φ ν) := by
  obtain ⟨y,d,hd,hy⟩ := D.rational
  obtain ⟨η,hreg,hsep⟩ := distant D.j D.w D.faithful _ y d hd hy
  refine ⟨⟨ν + η,D.regular _ (by rw [D.add]; exact hreg),D.rep η,
    ⟨η,D.hit η,rfl⟩,D.project _,D.keeps _,?_⟩⟩
  intro β hb
  by_cases he : ∃ s, D.w s (D.point (ν + η)) = D.point (ν + β)
  · obtain ⟨s,hs⟩ := he
    have he := hs
    rw [D.add,D.add] at he
    obtain ⟨g,hg⟩ := D.fixes s (hsep s (by rw [he,add_sub_cancel_left]; exact D.bound η hb))
    exact Or.inr ⟨g,D.inj (hs.symm.trans (hg _).symm)⟩
  · exact Or.inl (D.kills _ _ he)

end Extremal

end BMSZ.Counting.Continuation.Wall
