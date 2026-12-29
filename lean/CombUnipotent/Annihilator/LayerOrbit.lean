import CombUnipotent.Annihilator.LayerActions
import CombUnipotent.Annihilator.OrbitGenerators

/-! # Local finiteness and finite generation for arbitrary simple layers
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

theorem layer_locally_finite (v : N.V) :
    (Submodule.span ℂ (Set.range fun k ↦ layerCompact f k v)).FG := by
  obtain ⟨w, rfl⟩ := f.surj v
  obtain ⟨L, hL⟩ := f.q.exists_extend
  let L₀ : X.M.V →ₗ[ℂ] N.V := L
  have he (k : S.K.G) : L₀ (X.action k w.val) = layerCompact f k (f.q w) := by
    rw [← X.joint_right k]
    exact (LinearMap.congr_fun hL ⟨_, f.stable (FreeAlgebra.ι ℂ (Sum.inr k)) w⟩).trans
      (f.action _ w)
  have hf : ((Submodule.span ℂ (Set.range fun k ↦ X.action k w.val)).map L₀).FG :=
    (X.locallyFinite w.val).map L₀
  rw [Submodule.map_span, ← Set.range_comp] at hf
  simpa only [Function.comp_def, he] using hf

theorem layer_orbit_generates (h : N.Simple) {v : N.V} (hv : v ≠ 0) :
    Submodule.span ℂ {x | ∃ (a : D.U) (k : S.K.G),
      layerAlgebra f a (layerCompact f k v) = x} = ⊤ := by
  let s : Set N.V := {x | ∃ (a : D.U) (k : S.K.G),
    layerAlgebra f a (layerCompact f k v) = x}
  let W := Submodule.span ℂ s
  have hmem : v ∈ W := Submodule.subset_span
    (show v ∈ s from ⟨1, 1, by rw [map_one, map_one]; rfl⟩)
  let g : D.U ⊕ S.K.G → Module.End ℂ N.V := Sum.elim (layerAlgebra f) (layerCompact f)
  have he : N.d = FreeAlgebra.lift ℂ g := by
    apply FreeAlgebra.hom_ext
    funext i
    rw [Function.comp_apply, Function.comp_apply, FreeAlgebra.lift_ι_apply]
    cases i <;> rfl
  have stable (i) : W ≤ W.comap (g i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, k, rfl⟩
    rcases i with b | j
    · refine Submodule.subset_span (show _ ∈ s from ⟨b * a, k, ?_⟩)
      rw [map_mul]
      rfl
    · refine Submodule.subset_span (show _ ∈ s from
        ⟨F.twist (S.includeK.hom j) a, j * k, ?_⟩)
      change _ = layerCompact f j (layerAlgebra f a (layerCompact f k v))
      rw [map_mul, layer_compatible]
      rfl
  rcases h.2 W (by rw [he]; exact HCModule.stable_lift g W fun i _ hx ↦ stable i hx) with e|e
  · rw [e] at hmem
    exact (hv hmem).elim
  exact e

/-- A simple layer needs only the compact orbit of a nonzero vector. -/
theorem layer_generated (h : N.Simple) :
    Generated (R := D.U) { V := N.V, d := layerAlgebra f } := by
  have := h.1
  obtain ⟨v, hv⟩ := exists_ne (0 : N.V)
  exact generated_of_orbit _ _ (layer_locally_finite f v) (layer_orbit_generates f h hv)

end BMSZ.Counting.Continuation.AV.Composition
