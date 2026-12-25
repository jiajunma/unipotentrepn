import CombUnipotent.Orbit.WittData

/-! # A J-linear extension with specified kernel on a stable subspace -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Hermitian ClassicalSpace Analysis

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {q : Bool} {J : V →ₗ⋆[ℂ] V} {K : U →ₗ⋆[ℂ] U} {S F : Submodule ℂ V}

theorem Intertwines.range {f : V →ₗ[ℂ] U} (h : Intertwines J K f) :
    Stable K (LinearMap.range f) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨J x,(h x).symm⟩

/-- First retract onto S and then subtract the projection onto F.
The operator is the identity on its own image. -/
theorem JSquare.partial_projection (hj : JSquare q J) (hs : Stable J S)
    (hf : Stable J F) (hl : F ≤ S) :
    ∃ p : Module.End ℂ V, Intertwines J J p ∧ S ⊔ ker p = ⊤ ∧ S ⊓ ker p = F := by
  obtain ⟨a,ha,haS,hfix⟩ := hj.projection hs
  obtain ⟨b,hb,hbF,hfix'⟩ := hj.projection hf
  let p := a - b.comp a
  refine ⟨p,?_,?_,?_⟩
  · intro x
    simp only [p,LinearMap.sub_apply,map_sub,comp_apply]
    rw [ha,hb,ha]
  · apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨a x,haS _,x-a x,mem_ker.mpr ?_,add_sub_cancel _ _⟩
    simp [p,hfix _ (haS x)]
  · ext x
    rw [Submodule.mem_inf,mem_ker]
    constructor
    · rintro ⟨hx,hz⟩
      change a x - b (a x) = 0 at hz
      rw [hfix x hx,sub_eq_zero] at hz
      exact hz.symm ▸ hbF x
    · intro hx
      exact ⟨hl hx,by simp [p,hfix _ (hl hx),hfix' x hx]⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]

/-- The common extension step for the adjoint of S and the corner form.
The first equality means the map vanishes on some complement of S. -/
theorem JSquare.prescribed (hj : JSquare q J) (hk : JSquare q K)
    (hs : Stable J S) (hf : Stable J F) (hl : F ≤ S)
    (hd : finrank ℂ S ≤ finrank ℂ U + finrank ℂ F) :
    ∃ A : V →ₗ[ℂ] U, Intertwines J K A ∧ S ⊔ ker A = ⊤ ∧ S ⊓ ker A = F ∧
      (finrank ℂ S = finrank ℂ U + finrank ℂ F → S.map A = ⊤) := by
  obtain ⟨p,hp,ht,he⟩ := hj.partial_projection hs hf hl
  have hm : S.map p = range p := Submodule.map_eq_range_iff.mpr (codisjoint_iff.mpr ht)
  have hr := Parabolic.dim_image S p
  rw [hm,inf_comm,he] at hr
  obtain ⟨g,hg,hi⟩ := (hj.restrict hp.range).embedding hk (by omega)
  let A := g.comp p.rangeRestrict
  have hker : ker A = ker p := by
    ext x
    rw [mem_ker,mem_ker,show A x = g (p.rangeRestrict x) from rfl,← map_zero g,hi.eq_iff]
    exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
  refine ⟨A,?_,by rw [hker,ht],by rw [hker,he],?_⟩
  · intro x
    rw [show A x = g (p.rangeRestrict x) from rfl,hg]
    exact congrArg g (Subtype.ext (hp x))
  · intro heq
    have hm' := Parabolic.dim_image S A
    rw [hker,inf_comm,he] at hm'
    exact Submodule.eq_top_of_finrank_eq (by omega)

theorem JSquare.onto (hj : JSquare q J) (hk : JSquare q K)
    (hs : Stable J S) (hd : finrank ℂ U ≤ finrank ℂ S)
    (he : q → (finrank ℂ S - finrank ℂ U) % 2 = 0) :
    ∃ f : V →ₗ[ℂ] U, Intertwines J K f ∧ S ⊔ ker f = ⊤ ∧ S.map f = ⊤ := by
  obtain ⟨F,hl,hf,hF⟩ := hj.select hs (Nat.sub_le _ _) he
  obtain ⟨f,hg,ht,_,hm⟩ := hj.prescribed hk hs hf hl (by omega)
  exact ⟨f,hg,ht,hm (by omega)⟩

omit [FiniteDimensional ℂ V] in
theorem JSquare.stable_bot (J : V →ₗ⋆[ℂ] V) : Stable J ⊥ := by
  intro x hx
  rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _

end BMSZ.Orbit
