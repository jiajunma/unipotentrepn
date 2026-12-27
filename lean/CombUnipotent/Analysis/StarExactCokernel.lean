import CombUnipotent.Analysis.StarExactMatrix

/-!
# The middle and right-hand terms on pp. 46–47

The right-hand object J is the cokernel on integral quotients.
The raw map from the third tensor product is an open surjection.
Its kernel is the image of the middle integral radical.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open Topology

variable {E F U V W Z : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {A : Pairing E F} {B : Pairing U V} {i : E →ₗ[ℂ] U}

abbrev Carries.Cok (h : Carries A B i) := Star B ⧸ LinearMap.range h.map

def Carries.raw (h : Carries A B i) : U →ₗ[ℂ] h.Cok :=
  (LinearMap.range h.map).mkQ.comp B.ker.mkQ

theorem Carries.short_exact (h : Carries A B i) (hin : Function.Injective h.map) :
    Function.Injective h.map ∧
    LinearMap.ker (LinearMap.range h.map).mkQ = LinearMap.range h.map ∧
    Function.Surjective (LinearMap.range h.map).mkQ :=
  ⟨hin,Submodule.ker_mkQ _,Submodule.mkQ_surjective _⟩

theorem Carries.raw_zero (h : Carries A B i) (u : U) :
    h.raw u = 0 ↔ ∃ x, u - i x ∈ B.ker := by
  change (LinearMap.range h.map).mkQ (B.ker.mkQ u) = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
    refine ⟨x,?_⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    change B.ker.mkQ (u - i x) = 0
    rw [map_sub,sub_eq_zero]
    exact hz.symm
  · rintro ⟨x,hx⟩
    refine ⟨A.ker.mkQ x,?_⟩
    have he : B.ker.mkQ (u - i x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [map_sub, sub_eq_zero] at he
    exact he.symm

section Topology
variable [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace Z]

/-- Factor an open surjection through a quotient. No continuous section
of the quotient map is needed. -/
theorem through_open (q : U →ₗ[ℂ] W) (p : U →ₗ[ℂ] Z)
    (hq : Continuous q) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (hp : Continuous p) (ht : Function.Surjective p) (hu : IsOpenMap p)
    (hk : q.ker ≤ p.ker) :
    ∃ f : W →L[ℂ] Z, Function.Surjective f ∧ IsOpenMap f ∧ ∀ u, f (q u) = p u := by
  let e := q.quotKerEquivOfSurjective hs
  let f := (q.ker.liftQ p hk).comp e.symm.toLinearMap
  have he (u : U) : f (q u) = p u := by
    have heq : e (q.ker.mkQ u) = q u := q.quotKerEquivOfSurjective_apply_mk hs u
    change (q.ker.liftQ p hk) (e.symm (q u)) = _
    rw [← heq, e.symm_apply_apply]
    rfl
  have hc : Continuous f := by
    rw [(ho.isQuotientMap hq hs).continuous_iff, show f ∘ q = p from funext he]
    exact hp
  refine ⟨⟨f,hc⟩,fun z ↦ ?_,?_,he⟩
  · obtain ⟨u,rfl⟩ := ht z
    exact ⟨q u,he _⟩
  · intro s h
    have eq : f '' s = p '' (q ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨u,rfl⟩ := hs w
        exact ⟨u,hw,(he u).symm⟩
      · rintro ⟨u,hu',rfl⟩
        exact ⟨q u,hu',he _⟩
    change IsOpen (f '' s)
    rw [eq]
    exact hu _ (h.preimage hq)

variable [IsTopologicalAddGroup U]

theorem Carries.third_tensor (h : Carries A B i)
    (q : U →ₗ[ℂ] W) (hq : Continuous q) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (he : q.ker = LinearMap.range i) :
    ∃ f : W →L[ℂ] h.Cok, Function.Surjective f ∧ IsOpenMap f ∧
      (∀ u, f (q u) = h.raw u) ∧ f.toLinearMap.ker = B.ker.map q := by
  have hk : q.ker ≤ h.raw.ker := by
    rw [he]
    rintro _ ⟨x,rfl⟩
    exact (h.raw_zero _).mpr ⟨x,by simp⟩
  obtain ⟨f,hf,hfo,hf'⟩ := through_open q h.raw hq hs ho
    ((LinearMap.range h.map).continuous_mkQ.comp B.ker.continuous_mkQ)
    ((LinearMap.range h.map).mkQ_surjective.comp B.ker.mkQ_surjective)
    ((LinearMap.range h.map).isOpenMap_mkQ.comp B.ker.isOpenMap_mkQ) hk
  refine ⟨f,hf,hfo,hf',?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨u,rfl⟩ := hs w
    obtain ⟨x,hx⟩ := (h.raw_zero u).mp ((hf' u).symm.trans hw)
    refine ⟨u - i x,hx,?_⟩
    have hz : q (i x) = 0 := LinearMap.mem_ker.mp (he.symm ▸ LinearMap.mem_range_self i x)
    rw [map_sub,hz,sub_zero]
  · rintro ⟨u,hu,rfl⟩
    exact (hf' u).trans ((h.raw_zero u).mpr ⟨0,by simpa using hu⟩)

end Topology
end BMSZ.Analysis.StarExact
