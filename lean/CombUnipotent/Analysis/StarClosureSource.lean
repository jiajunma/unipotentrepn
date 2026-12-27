import CombUnipotent.Analysis.StarExactSource

/-!
# Descent to the third coinvariant space using only closure of the image

A closed image in the middle integral quotient suffices, even when
the range in the completed tensor itself has not been proved closed.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

variable {E F U V W H : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A : Pairing E F} {B : Pairing U V} {i : E →ₗ[ℂ] U}
  [TopologicalSpace U] [TopologicalSpace W] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℂ U] {q : U →ₗ[ℂ] W}

omit [IsTopologicalAddGroup U] [ContinuousConstSMul ℂ U] in
theorem Carries.raw_closed (h : Carries A B i)
    (hc : IsClosed (LinearMap.range h.map : Set (Star B))) :
    IsClosed (h.raw.ker : Set U) := by
  have he : (h.raw.ker : Set U) =
      B.ker.mkQ ⁻¹' (LinearMap.range h.map : Set (Star B)) := by
    ext u
    exact (Submodule.Quotient.mk_eq_zero _)
  rw [he]
  exact hc.preimage B.ker.continuous_mkQ

omit [TopologicalSpace W] in
theorem Carries.projected_iff (h : Carries A B i)
    (he : q.ker = (LinearMap.range i).topologicalClosure)
    (hc : IsClosed (LinearMap.range h.map : Set (Star B))) (u : U) :
    q u ∈ B.ker.map q ↔ h.raw u = 0 := by
  have hk : q.ker ≤ h.raw.ker := by
    rw [he]
    apply Submodule.topologicalClosure_minimal _ _ (h.raw_closed hc)
    rintro _ ⟨x,rfl⟩
    exact (h.raw_zero _).mpr ⟨x,by simp⟩
  constructor
  · rintro ⟨v,hv,hvu⟩
    have hu : h.raw (u - v) = 0 := hk (show u - v ∈ q.ker from
      LinearMap.mem_ker.mpr (by rw [map_sub,hvu,sub_self]))
    rw [map_sub,sub_eq_zero] at hu
    exact hu.trans ((h.raw_zero _).mpr ⟨0,by simpa using hv⟩)
  · intro hu
    obtain ⟨x,hx⟩ := (h.raw_zero _).mp hu
    have hi : i x ∈ q.ker := by
      rw [he]
      exact (LinearMap.range i).le_topologicalClosure (LinearMap.mem_range_self i x)
    exact ⟨u-i x,hx,by rw [map_sub,LinearMap.mem_ker.mp hi,sub_zero]⟩

variable [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]

/-- Hausdorff coinvariants of the third space surject onto the actual
cokernel. The kernel criterion is unchanged by passage to closure. -/
theorem theorem_7_12_d_closure (h : Carries A B i)
    (hq : Continuous q) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (he : q.ker = (LinearMap.range i).topologicalClosure)
    (hc : IsClosed (LinearMap.range h.map : Set (Star B)))
    (σ : H → U →L[ℂ] U) (ρ : H → W →L[ℂ] W)
    (hint : ∀ g u, q (σ g u) = ρ g (q u))
    (hinv : ∀ g u v, B (σ g u) v = B u v) :
    ∃ D : (W ⧸ relations ρ) →L[ℂ] h.Cok, Function.Surjective D ∧ IsOpenMap D ∧
      (∀ u, D ((relations ρ).mkQ (q u)) = h.raw u) ∧
      (∀ w, D ((relations ρ).mkQ w) = 0 ↔ w ∈ B.ker.map q) ∧
      (Function.Injective D ↔ B.ker.map q = relations ρ) := by
  have hk : IsClosed (B.ker.map q : Set W) := by
    rw [← (ho.isQuotientMap hq hs).isClosed_preimage]
    have heq : q ⁻¹' (B.ker.map q : Set W) = (h.raw.ker : Set U) :=
      Set.ext (fun u ↦ h.projected_iff he hc u)
    rw [heq]
    exact h.raw_closed hc
  have hr : relations ρ ≤ B.ker.map q := by
    apply Submodule.topologicalClosure_minimal _ _ hk
    rw [Submodule.span_le]
    rintro _ ⟨g,w,rfl⟩
    obtain ⟨u,rfl⟩ := hs w
    refine ⟨σ g u - u,(mem_radical B _).mpr (fun v ↦ ?_),by rw [map_sub,hint]⟩
    rw [map_sub,LinearMap.sub_apply,hinv,sub_self]
  let Q := (relations ρ).mkQ.comp q
  have hQ : Q.ker ≤ h.raw.ker := by
    intro u hu
    exact (h.projected_iff he hc u).mp (hr ((Submodule.Quotient.mk_eq_zero _).mp hu))
  obtain ⟨D,hd,hdo,hD⟩ := through_open Q h.raw
    ((relations ρ).continuous_mkQ.comp hq) ((relations ρ).mkQ_surjective.comp hs)
    ((relations ρ).isOpenMap_mkQ.comp ho)
    ((LinearMap.range h.map).continuous_mkQ.comp B.ker.continuous_mkQ)
    ((LinearMap.range h.map).mkQ_surjective.comp B.ker.mkQ_surjective)
    ((LinearMap.range h.map).isOpenMap_mkQ.comp B.ker.isOpenMap_mkQ) hQ
  have hz (w : W) : D ((relations ρ).mkQ w) = 0 ↔ w ∈ B.ker.map q := by
    obtain ⟨u,rfl⟩ := hs w
    change D (Q u) = 0 ↔ _
    rw [hD,h.projected_iff he hc]
  refine ⟨D,hd,hdo,hD,hz,?_⟩
  constructor
  · intro hj
    refine le_antisymm (fun w hw ↦ ?_) hr
    exact (Submodule.Quotient.mk_eq_zero _).mp (hj (((hz w).mpr hw).trans (map_zero D).symm))
  · intro heq
    apply (injective_iff_map_eq_zero D).mpr
    intro z hD'
    obtain ⟨w,rfl⟩ := (relations ρ).mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (heq ▸ (hz w).mp hD')

end BMSZ.Analysis.StarExact
