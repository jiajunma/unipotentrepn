import CombUnipotent.Analysis.ThetaCompactTypes

/-! # Finite-dimensional subspaces stable under all compact intertwiners -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open Module LinearMap

variable {K V X Y : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def restrictAction (r : K →* Module.End ℂ X) (S : Submodule ℂ X)
    (h : ∀ k x, x ∈ S → r k x ∈ S) : K →* Module.End ℂ S where
  toFun k := (r k).restrict (h k)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change r 1 x.val = x.val
    rw [map_one];rfl)
  map_mul' a b := LinearMap.ext fun x ↦ Subtype.ext (by
    change r (a*b) x.val = r a (r b x.val)
    rw [map_mul];rfl)

def maps (V : Type) [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ X) :
    Submodule ℂ (V →ₗ[ℂ] X) := LinearMap.range (post V S.subtype)

theorem mem_maps {f : V →ₗ[ℂ] X} {S : Submodule ℂ X} :
    f ∈ maps V S ↔ ∀ v, f v ∈ S := by
  constructor
  · rintro ⟨g,rfl⟩ v
    exact (g v).prop
  exact fun h ↦ ⟨f.codRestrict S h,rfl⟩

theorem maps_finite [FiniteDimensional ℂ V] (S : Submodule ℂ X)
    [FiniteDimensional ℂ S] : FiniteDimensional ℂ (maps V S) := by
  unfold maps
  infer_instance

theorem maps_stable {r : K →* Module.End ℂ X} (s : K →* Module.End ℂ V)
    {S : Submodule ℂ X} (h : ∀ k x, x ∈ S → r k x ∈ S) :
    ∀ k f, f ∈ maps V S → homAction s r k f ∈ maps V S :=
  fun k _ hf ↦ mem_maps.mpr (fun _ ↦ h k _ (mem_maps.mp hf _))

variable {r : K →* Module.End ℂ X}

theorem FiniteTypes.saturate (h : FiniteTypes r) (S : Submodule ℂ X) [FiniteDimensional ℂ S]
    (hs : ∀ k x, x ∈ S → r k x ∈ S) :
    ∃ R : Submodule ℂ X, FiniteDimensional ℂ R ∧ S ≤ R ∧
      ∀ T : Module.End ℂ X, (∀ k, Commute T (r k)) → ∀ x ∈ R, T x ∈ R := by
  let τ := restrictAction r S hs
  obtain ⟨W,hw,he⟩ := h τ
  let U := {x : X | ∃ f : S →ₗ[ℂ] X, (∀ k w, f (τ k w) = r k (f w)) ∧ ∃ w, f w = x}
  let R := Submodule.span ℂ U
  have hr : R ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,w,rfl⟩
    exact he _ hf _
  refine ⟨R,Submodule.finiteDimensional_of_le hr,?_,?_⟩
  · exact fun x hx ↦ Submodule.subset_span ⟨S.subtype,fun _ _ ↦ rfl,⟨x,hx⟩,rfl⟩
  intro T ht x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f,hf,w,rfl⟩ := hy
    refine Submodule.subset_span ⟨T.comp f,?_,w,rfl⟩
    intro k z
    rw [LinearMap.comp_apply,hf,LinearMap.comp_apply]
    exact DFunLike.congr_fun (ht k).eq _
  | zero => rw [map_zero];exact R.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add];exact R.add_mem h₁ h₂
  | smul a _ _ hx => rw [map_smul];exact R.smul_mem a hx

theorem FiniteTypes.saturate_hom [FiniteDimensional ℂ V] (h : FiniteTypes r)
    (s : K →* Module.End ℂ V) (S : Submodule ℂ X) [FiniteDimensional ℂ S]
    (hs : ∀ k x, x ∈ S → r k x ∈ S) :
    ∃ R : Submodule ℂ (V →ₗ[ℂ] X), FiniteDimensional ℂ R ∧ maps V S ≤ R ∧
      ∀ T : Module.End ℂ (V →ₗ[ℂ] X), (∀ k, Commute T (homAction s r k)) →
        ∀ f ∈ R, T f ∈ R := by
  have := maps_finite (V := V) S
  have hg : FiniteTypes (homAction s r) := h.hom s
  exact hg.saturate _ (maps_stable s hs)

theorem FiniteTypes.locally_finite (h : FiniteTypes r)
    (hf : ∀ x, FiniteDimensional ℂ (orbit r x)) (A B T U : Module.End ℂ X)
    (ha : ∀ k, Commute A (r k)) (hb : ∀ k, Commute B (r k))
    (ht : ∀ k, Commute T (r k)) (hu : ∀ k, Commute U (r k)) : LocallyFinite A B T U := by
  intro x
  have := hf x
  obtain ⟨R,hr,hle,hs⟩ := h.saturate _ (orbit_stable r x)
  exact ⟨R,hr,hle (self_mem_orbit r x),hs _ ha,hs _ hb,hs _ ht,hs _ hu⟩

end BMSZ.Analysis.SectionTen.HarishChandra
