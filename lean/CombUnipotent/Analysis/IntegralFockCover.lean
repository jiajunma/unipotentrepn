import CombUnipotent.Analysis.SphericalRootsFinite
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! # Lifting real one-parameter groups through finite covers -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Cover
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Group H] [TopologicalSpace H] (P : Cover G H)

theorem covering (hf : (P.proj.ker : Set G).Finite) : IsCoveringMap P.proj := by
  refine isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (P.proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_
      ((isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr ?_))
  · intro x _
    obtain ⟨y,rfl⟩ := P.onto x
    refine (hf.image (· * y)).subset ?_
    intro z hz
    have e : P.proj z = P.proj y := hz
    exact ⟨z * y⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,mul_inv_cancel]),
      inv_mul_cancel_right _ _⟩
  · intro x _
    obtain ⟨U,hu,ho,hi⟩ := P.neighborhood hf x
    exact ⟨U,ho.mem_nhds hu,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (P.cont.comp continuous_subtypeVal) hi.injective (P.openMap.domRestrict ho)⟩

theorem lift_line (hf : (P.proj.ker : Set G).Finite)
    (a : ℝ → H) (ha : Continuous a) (h0 : a 0 = 1)
    (hadd : ∀ s t, a (s+t) = a s * a t) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s+t) = γ s * γ t) ∧ Continuous γ ∧
      ∀ t, P.proj (γ t) = a t := by
  have h := P.covering hf
  obtain ⟨γ,⟨hz,he⟩,_⟩ := h.existsUnique_continuousMap_lifts (⟨a,ha⟩ : C(ℝ,H))
    0 1 ((map_one P.proj).trans h0.symm)
  have hγ (t : ℝ) : P.proj (γ t) = a t := congrFun he t
  refine ⟨γ,hz,?_,γ.continuous,hγ⟩
  intro s t
  refine congrFun (h.eq_of_comp_eq (g₁ := fun u ↦ γ (s+u)) (g₂ := fun u ↦ γ s * γ u)
    (γ.continuous.comp (continuous_const.add continuous_id))
    (continuous_const.mul γ.continuous) ?_ 0 (by simp [hz])) t
  funext u
  simp only [Function.comp_apply,map_mul,hγ,hadd]

end BMSZ.Analysis.Positive.ClassicalRoots.Cover
