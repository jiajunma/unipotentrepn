import CombUnipotent.Symmetric.MarkedDiagonalVelocity

/-! # From compact diagonal entries and lifted rays to the complexified tangent space -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (K : Subgroup G)
  (B : Basis (Fin n) ℂ V) (x : Marked n) (u : Bool)

/-- A coordinate description at the group level. The lift only specifies the
action on basis vectors and the regularity of the extra scalar coordinate. -/
structure CircleCoordinates : Prop where
  entries (k : G) (hk : k ∈ K) :
    ∃ z ∈ x.circleGroup u, ∀ i, ρ k (B i) = values z i • B i
  lift (v : x.motions u) (hv : ∀ t : ℝ, ray (t • v) ∈ x.circleGroup u) :
    ∃ c : ℝ → G, Continuous c ∧ c 0 = 1 ∧ (∀ t, c t ∈ K) ∧
      DifferentiableAt ℝ (fun t ↦ φ (c t)) 0 ∧
      ∀ t i, ρ (c t) (B i) = values (ray (t • v)) i • B i

variable {ρ φ K B x u} (h : CircleCoordinates ρ φ K B x u)

include h

theorem CircleCoordinates.compact_velocity_iff (X : End ℂ V) :
    Velocity ρ φ K X ↔ ∃ v ∈ x.circleDirections u, diagonalMap B v = X := by
  constructor
  · rintro ⟨c, _, h₀, hc, _, hd⟩
    choose z hz he using fun t ↦ h.entries (c t) (hc t)
    exact velocity_to_diagonal B hd h₀ z hz he
  · rintro ⟨_, ⟨v, rfl, hv⟩, rfl⟩
    obtain ⟨c, hc, h₀, hk, hs, he⟩ := h.lift v hv
    exact ⟨c, hc, h₀, hk, hs, derivative_of_ray B v he⟩

theorem CircleCoordinates.complexTangent_eq :
    complexTangent ρ φ K = (x.compactPart u).map (diagonalMap B) := by
  have he : {X | Velocity ρ φ K X} = diagonalMap B '' x.circleDirections u :=
    Set.ext fun X ↦ h.compact_velocity_iff X
  rw [complexTangent, he, ← Submodule.map_span, span_compact]

theorem CircleCoordinates.diagonal_mem_iff (v : Fin n → ℂ) :
    diagonalMap B v ∈ complexTangent ρ φ K ↔ v ∈ x.compactPart u := by
  rw [h.complexTangent_eq, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, e⟩ ↦ (diagonalMap_injective B e) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

theorem CircleCoordinates.coroot_mem_iff {i j : Fin n} (hij : i ≠ j) :
    (dualRoot B i j).val ∈ complexTangent ρ φ K ↔ x.imaginary u i j := by
  rw [← diagonalMap_coroot, h.diagonal_mem_iff, imaginary, and_iff_right hij]

end BMSZ.Counting.Symmetric.Marked.Cartan
