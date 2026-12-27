import CombUnipotent.Moment.Image

/-! # Removing a radical equivariantly without changing the pulled back form -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable {T : Module.End ℂ V}

/-- Average a retraction over the grading involution. -/
theorem retraction (ht : ∀ x, T (T x) = x) (P : Submodule ℂ V)
    (hs : ∀ x ∈ P, T x ∈ P) :
    ∃ r : Module.End ℂ V, (∀ x, r x ∈ P) ∧ (∀ x ∈ P, r x = x) ∧
      ∀ x, T (r x) = r (T x) := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let u := P.projection Q hQ
  have hu (x : V) : u x ∈ P := Submodule.projection_apply_mem hQ x
  have hr (x : V) (hx : x ∈ P) : u x = x :=
    Submodule.projection_apply_left hQ ⟨x,hx⟩
  refine ⟨(2 : ℂ)⁻¹ • (u + T.comp (u.comp T)),?_,?_,?_⟩
  · intro x
    exact P.smul_mem _ (P.add_mem (hu x) (hs _ (hu (T x))))
  · intro x hx
    change (2 : ℂ)⁻¹ • (u x + T (u (T x))) = x
    rw [hr x hx,hr _ (hs _ hx),ht,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  · intro x
    change T ((2 : ℂ)⁻¹ • (u x + T (u (T x)))) =
      (2 : ℂ)⁻¹ • (u (T x) + T (u (T (T x))))
    rw [map_smul,map_add,ht,ht,add_comm]

variable (D : Space ε d W) (f : V →ₗ[ℂ] W)

def null := (D.B.orthogonal (range f)).comap f

theorem mem_null (x : V) : x ∈ D.null f ↔ ∀ y, D.B (f y) (f x) = 0 := by
  constructor
  · exact fun hx y ↦ hx _ (mem_range_self f y)
  · rintro h _ ⟨y,rfl⟩
    exact h y

theorem resolve (ht : ∀ x, T (T x) = x) (hf : ∀ x, D.S (f x) = f (T x)) :
    ∃ g : V →ₗ[ℂ] W, (∀ x, D.S (g x) = g (T x)) ∧
      (∀ x y, D.B (g x) (g y) = D.B (f x) (f y)) ∧
      (D.B.restrict (range g)).Nondegenerate := by
  have hs : ∀ x ∈ D.null f, T x ∈ D.null f := by
    intro x hx
    apply (D.mem_null f _).mpr
    intro y
    rw [← hf,← D.inv (f y),D.mult,hf,(D.mem_null f _).mp hx,mul_zero]
  obtain ⟨r,hr,hu,hc⟩ := retraction ht _ hs
  let g := f - f.comp r
  have he (x y) : D.B (g x) (g y) = D.B (f x) (f y) := by
    have hz (u v) : D.B (f u) (f (r v)) = 0 := (D.mem_null f _).mp (hr v) u
    change D.B (f x - f (r x)) (f y - f (r y)) = _
    rw [map_sub D.B,LinearMap.sub_apply,map_sub,map_sub,hz,hz,D.reflexive _ _ (hz y x)]
    simp
  refine ⟨g,?_,he,?_⟩
  · intro x
    change D.S (f x - f (r x)) = f (T x) - f (r (T x))
    rw [map_sub,hf,hf,hc]
  · have hn : ∀ x : range g, (∀ y : range g, D.B y x = 0) → x = 0 := by
      rintro ⟨_,x,rfl⟩ hx
      have hx' : x ∈ D.null f :=
        (D.mem_null f _).mpr (fun y ↦ (he y x).symm.trans (hx (g.rangeRestrict y)))
      apply Subtype.ext
      change f x - f (r x) = 0
      rw [hu x hx',sub_self]
    exact ⟨fun x hx ↦ hn x fun y ↦ D.reflexive _ _ (hx y),hn⟩

end Space

end BMSZ.Moment
