import CombUnipotent.Orbit.ParabolicLeadingOpen

/-!
# The forms on the actual kernel in JAMS A.6

Use the right radical to express regularity intrinsically on a vector space.
The extension across a specified complement will vanish on that complement.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}


variable {K L : Submodule ℂ W} {J : W →ₗ⋆[ℂ] W}

theorem restrict_radical (B : LinearMap.BilinForm ℂ W) (K : Submodule ℂ W) :
    (ker (B.restrict K).flip).map K.subtype = radical B K := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.prop,fun z hz ↦ LinearMap.congr_fun (mem_ker.mp hy) ⟨z,hz⟩⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨x,hx⟩,mem_ker.mpr ?_,rfl⟩
    ext z
    exact hy z z.prop

def RegularOn (o : Bool) (B : LinearMap.BilinForm ℂ V) : Prop :=
  B.Nondegenerate ∨ (o = false ∧ Odd (finrank ℂ V) ∧ finrank ℂ (ker B.flip) = 1)

theorem regular_restrict (o : Bool) (B : LinearMap.BilinForm ℂ W) (K : Submodule ℂ W) :
    RegularOn o (B.restrict K) ↔ RegularForm o B K := by
  have he := (Submodule.equivMapOfInjective K.subtype K.subtype_injective
    (ker (B.restrict K).flip)).finrank_eq
  rw [restrict_radical] at he
  rw [RegularOn,RegularForm,he]

/-- Regular real forms of the opposite symmetry. -/
structure KernelForm (ε : ℂ) (o : Bool) (I : V →ₗ⋆[ℂ] V) where
  form : LinearMap.BilinForm ℂ V
  skew : ∀ x y, form x y + ε * form y x = 0
  real : ∀ x y, form (I x) (I y) = conj (form x y)
  regular : RegularOn (!o) form

theorem projection_intertwines (hK : Hermitian.Stable J K)
    (hL : Hermitian.Stable J L) (hc : IsCompl K L) :
    Intertwines J hK.op (K.projectionOnto L hc) := by
  intro x
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (show x ∈ K ⊔ L by rw [hc.sup_eq_top]; trivial)
  have h₁ (v : W) (hv : v ∈ K) : K.projectionOnto L hc v = ⟨v,hv⟩ :=
    Submodule.projectionOnto_apply_left hc ⟨v,hv⟩
  have h₂ (v : W) (hv : v ∈ L) : K.projectionOnto L hc v = 0 :=
    Submodule.projectionOnto_apply_right hc ⟨v,hv⟩
  rw [map_add (K.projectionOnto L hc),h₁ _ hy,h₂ _ hz,add_zero,map_add J,
    map_add (K.projectionOnto L hc),h₁ _ (hK _ hy),h₂ _ (hL _ hz),add_zero]
  rfl

end BMSZ.Orbit.Parabolic
