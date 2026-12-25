import CombUnipotent.Orbit.WittData

/-! # Restriction to a subspace stable under J and L -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {P Q : Submodule ℂ V} {s : Kind}

/-- A subspace to which the full classical-space structure restricts. -/
structure Adapted (C : ClassicalSpace V) (P : Submodule ℂ V) : Prop where
  real : Stable C.J P
  cartan : ∀ x ∈ P, C.L x ∈ P

namespace Adapted

def space (h : Adapted C P) : ClassicalSpace P where
  ε := C.ε
  d := C.d
  ε_sq := C.ε_sq
  d_sq := C.d_sq
  B := C.B.restrict P
  J := h.real.op
  L := C.L.restrict h.cartan
  B_swap x y := C.B_swap x y
  J_sq x := Subtype.ext (C.J_sq x)
  L_sq x := Subtype.ext (C.L_sq x)
  B_J x y := C.B_J x y
  B_L x y := C.B_L x y
  comm x := Subtype.ext (C.comm x)
  pos x hx := C.pos x.val fun h ↦ hx (Subtype.ext h)

theorem row (h : Adapted C P) (hs : RowType C s 0) : RowType h.space s 0 :=
  ⟨hs.dot,hs.square⟩

theorem J_iff (h : Adapted C P) (x : V) : C.J x ∈ P ↔ x ∈ P := by
  refine ⟨fun hx ↦ ?_,h.real _⟩
  have he := h.real _ hx
  have hn : C.ε * C.d ≠ 0 := mul_ne_zero (left_ne_zero_of_mul_eq_one C.ε_sq)
    (left_ne_zero_of_mul_eq_one C.d_sq)
  rwa [C.J_sq,P.smul_mem_iff hn] at he

theorem perp (h : Adapted C P) : Adapted C (C.B.orthogonal P) := by
  constructor
  · intro x hx y hy
    obtain ⟨z,rfl⟩ := C.J_surjective y
    rw [C.B_J,hx _ ((h.J_iff _).mp hy),map_zero]
  · intro x hx y hy
    have he := C.L_move y x
    rw [hx _ (h.cartan _ hy)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (left_ne_zero_of_mul_eq_one C.d_sq)

theorem compl [FiniteDimensional ℂ V] (h : Adapted C P) :
    IsCompl P (C.B.orthogonal P) := by
  refine BilinForm.isCompl_orthogonal_of_restrict_nondegenerate ?_ h.space.nondegenerate
  intro x y hxy
  change C.B y x = 0
  rw [C.B_swap,show C.B x y = 0 from hxy,mul_zero]

theorem neg_perp (_h : Adapted C P) {x y : V} (hx : x ∈ P) (hy : y ∈ C.B.orthogonal P) :
    C.B y x = 0 := by rw [C.B_swap,hy _ hx,mul_zero]

end Adapted

/-- A real isotropic flag of length one. All ranks are complex. -/
structure Isotropic (C : ClassicalSpace V) (P : Submodule ℂ V) : Prop where
  real : Stable C.J P
  null : ∀ x ∈ P, ∀ y ∈ P, C.B x y = 0

namespace Isotropic

theorem bot (C : ClassicalSpace V) : Isotropic C ⊥ := by
  constructor <;> simp [Stable]

theorem sup (hp : Isotropic C P) (hq : Isotropic C Q) (ho : Q ≤ C.B.orthogonal P) :
    Isotropic C (P ⊔ Q) := by
  refine ⟨hp.real.sup hq.real,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  have hh : C.B v w = 0 := by rw [C.B_swap,ho hv _ hw,mul_zero]
  simp [hp.null _ hu _ hw,hq.null _ hv _ hz,ho hz _ hu,hh]

/-- The Cartan operator provides a canonical opposite isotropic subspace. -/
def opposite (C : ClassicalSpace V) (P : Submodule ℂ V) := P.map C.L

theorem partner (hp : Isotropic C P) : Isotropic C (opposite C P) := by
  refine ⟨Intertwines.image (fun v ↦ C.comm v) hp.real,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [C.B_L,hp.null _ hx _ hy]

theorem disjoint (hp : Isotropic C P) : Disjoint P (opposite C P) := by
  apply Submodule.disjoint_def.mpr
  rintro _ hx ⟨y,hy,rfl⟩
  by_contra hn
  have hn' : y ≠ 0 := by rintro rfl; simp at hn
  have ht := C.pos y hn'
  rw [hp.null _ hx _ (hp.real _ hy),Complex.zero_re] at ht
  exact ht.false

theorem plane (hp : Isotropic C P) : Adapted C (P ⊔ opposite C P) := by
  refine ⟨hp.real.sup hp.partner.real,?_⟩
  intro x hx
  obtain ⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,C.L_sq,add_comm]
  exact Submodule.add_mem_sup (P.smul_mem _ hv) ⟨y,hy,rfl⟩

def middle (C : ClassicalSpace V) (P : Submodule ℂ V) := C.B.orthogonal (P ⊔ opposite C P)

theorem adapted (hp : Isotropic C P) : Adapted C (middle C P) := hp.plane.perp

theorem middle_le (C : ClassicalSpace V) (P : Submodule ℂ V) :
    middle C P ≤ C.B.orthogonal P := fun _ hx _ hy ↦ hx _ (Submodule.mem_sup_left hy)

theorem opposite_dim (C : ClassicalSpace V) (P : Submodule ℂ V) :
    finrank ℂ (opposite C P) = finrank ℂ P := by
  have hi : Function.Injective C.L := by
    intro x y he
    have hh := congrArg C.L he
    rw [C.L_sq,C.L_sq] at hh
    exact smul_right_injective _ (left_ne_zero_of_mul_eq_one C.d_sq) hh
  let f := C.L.comp P.subtype
  have hf : Function.Injective f := hi.comp P.subtype_injective
  have hr : range f = opposite C P := by unfold f; rw [range_comp,Submodule.range_subtype]; rfl
  rw [← hr,finrank_range_of_inj hf]

theorem dimension [FiniteDimensional ℂ V] (hp : Isotropic C P) :
    finrank ℂ (middle C P) + 2 * finrank ℂ P = finrank ℂ V := by
  have he := Submodule.finrank_add_eq_of_isCompl hp.plane.compl
  rw [Hermitian.dim_sup hp.disjoint,opposite_dim] at he
  rw [two_mul,add_comm]
  exact he

end Isotropic
end BMSZ.Orbit
