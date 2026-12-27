import CombUnipotent.Analysis.StarExactCokernel

/-!
# The k−2 source in Theorem 7.12(d)

The closed image input is used only in passing to Hausdorff
coinvariants. The target J can be a proper quotient of that source.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open Topology

variable {E F U V W H : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A : Pairing E F} {B : Pairing U V} {i : E →ₗ[ℂ] U}
  [TopologicalSpace U] [TopologicalSpace W] [IsTopologicalAddGroup U]
  {q : U →ₗ[ℂ] W}

/-- The closed-image input in the Casselman–Wallach category is equivalent
to closedness of the projected integral radical in the third tensor space. -/
theorem Carries.closed_iff (h : Carries A B i) (hq : Continuous q)
    (hs : Function.Surjective q) (ho : IsOpenMap q) (he : q.ker = LinearMap.range i) :
    IsClosed (LinearMap.range h.map : Set (Star B)) ↔ IsClosed (B.ker.map q : Set W) := by
  obtain ⟨f,_,_,hf,hk⟩ := h.third_tensor q hq hs ho he
  rw [← B.ker.isQuotientMap_mkQ.isClosed_preimage,← (ho.isQuotientMap hq hs).isClosed_preimage,
    ← hk]
  have eq : B.ker.mkQ ⁻¹' (LinearMap.range h.map : Set (Star B)) =
      q ⁻¹' (f.toLinearMap.ker : Set W) := by
    ext u
    change B.ker.mkQ u ∈ LinearMap.range h.map ↔ f (q u) = 0
    rw [hf]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  rw [eq]

variable [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]

/-- The algebraic differences are already in the projected radical. The
topological closure enters exactly here. -/
theorem Carries.relations_le (h : Carries A B i) (hq : Continuous q)
    (hs : Function.Surjective q) (ho : IsOpenMap q) (he : q.ker = LinearMap.range i)
    (hc : IsClosed (LinearMap.range h.map : Set (Star B)))
    (σ : H → U →L[ℂ] U) (ρ : H → W →L[ℂ] W)
    (hint : ∀ g u, q (σ g u) = ρ g (q u))
    (hinv : ∀ g u v, B (σ g u) v = B u v) : relations ρ ≤ B.ker.map q := by
  apply Submodule.topologicalClosure_minimal _ _ ((h.closed_iff hq hs ho he).mp hc)
  rw [Submodule.span_le]
  rintro _ ⟨g,w,rfl⟩
  obtain ⟨u,rfl⟩ := hs w
  refine ⟨σ g u - u,(mem_radical B _).mpr (fun v ↦ ?_),by rw [map_sub,hint]⟩
  rw [map_sub,LinearMap.sub_apply,hinv,sub_self]

/-- The exact sequence and the topological quotient map of Theorem 7.12(d).
The kernel of the latter is computed on every representative. -/
theorem theorem_7_12_d (h : Carries A B i) (hin : Function.Injective h.map)
    (hq : Continuous q) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (he : q.ker = LinearMap.range i)
    (hc : IsClosed (LinearMap.range h.map : Set (Star B)))
    (σ : H → U →L[ℂ] U) (ρ : H → W →L[ℂ] W)
    (hint : ∀ g u, q (σ g u) = ρ g (q u))
    (hinv : ∀ g u v, B (σ g u) v = B u v) :
    Function.Injective h.map ∧
    LinearMap.ker (LinearMap.range h.map).mkQ = LinearMap.range h.map ∧
    Function.Surjective (LinearMap.range h.map).mkQ ∧
    ∃ D : (W ⧸ relations ρ) →L[ℂ] h.Cok, Function.Surjective D ∧ IsOpenMap D ∧
      (∀ u, D ((relations ρ).mkQ (q u)) = h.raw u) ∧
      (∀ w, D ((relations ρ).mkQ w) = 0 ↔ w ∈ B.ker.map q) ∧
      (Function.Injective D ↔ B.ker.map q = relations ρ) := by
  obtain ⟨_,hk,hp⟩ := h.short_exact hin
  obtain ⟨f,hf,hfo,hf',hfker⟩ := h.third_tensor q hq hs ho he
  have hr := h.relations_le hq hs ho he hc σ ρ hint hinv
  obtain ⟨D,hd,hdo,hD⟩ := through_open (relations ρ).mkQ f.toLinearMap
    (relations ρ).continuous_mkQ (relations ρ).mkQ_surjective (relations ρ).isOpenMap_mkQ
    f.continuous hf hfo (by rw [Submodule.ker_mkQ,hfker]; exact hr)
  have hz (w : W) : D ((relations ρ).mkQ w) = 0 ↔ w ∈ B.ker.map q := by
    rw [hD,← hfker,LinearMap.mem_ker]
  refine ⟨hin,hk,hp,D,hd,hdo,fun u ↦ (hD _).trans (hf' u),hz,?_⟩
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
