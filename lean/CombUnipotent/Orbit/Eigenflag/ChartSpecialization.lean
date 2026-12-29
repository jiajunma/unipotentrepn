import CombUnipotent.Orbit.Eigenflag.ChartClosed
import CombUnipotent.Orbit.Eigenflag.RegularSpecialization
import CombUnipotent.Orbit.Eigenflag.RegularPlane
import CombUnipotent.Orbit.Eigenflag.ProductVariation

/-! # Specializing the graph incidence along a regular family of planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {r : (V ⧸ P) →ₗ[ℂ] V} {h : quotient_section P r}
  {τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {u : E ≃ₗ[ℂ] (τ → ℂ)} {S : Set E}

/-- Closedness under specialization along a regular map in a
graph chart. The parameter set need only meet every principal open
containing the origin. -/
theorem chart_specialization (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    {F : E → ChartSpace C P} (hf : regular_vector u F)
    (hs : meets_origin u S) (hi : ∀ y ∈ S, F y ∈ chart_points C T xs k h) :
    F 0 ∈ chart_points C T xs k h := by
  let e := (Module.finBasis ℂ (ChartSpace C P)).equivFun
  exact chart_points_closed (e := e) ht hd (hf.hull hs hi)

/-- A plane transported by an operator regular near the identity
can be specialized without a prior choice of a graph chart. -/
theorem plane_specialization (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    {M : E → Module.End ℂ V} (hm : regular_vector u M) (h₀ : M 0 = 1)
    {Y : E → C.g} {a : E → ℂ} (hy : regular_vector u Y) (ha : regular_vector u a)
    (hs : meets_origin u S)
    (hi : ∀ y ∈ S, incidence C xs k (T + (Y y).val) (a y) (P.map (M y))) :
    incidence C xs k (T + (Y 0).val) (a 0) P := by
  obtain ⟨r,h⟩ := section_exists P
  let F := fun y ↦ (Y y,a y,plane_coordinate h (M y))
  have hf : regular_vector u F := hy.prod (ha.prod (hm.plane h₀ h))
  have hn := hm.near_graph h₀ h
  have hc : meets_origin u {y | F y ∈ chart_points C T xs k h} := by
    apply hs.restrict hn
    intro y hy he
    have hh := hi y hy
    rw [he] at hh
    exact hh
  have hh := chart_specialization ht hd hf hc (fun _ h ↦ h)
  change incidence C xs k _ _ (graph_plane h (plane_coordinate h (M 0))) at hh
  rw [← hn.origin,h₀,show P.map (1 : Module.End ℂ V) = P from Submodule.map_id P] at hh
  exact hh

end BMSZ.Orbit.Eigenflag
