import CombUnipotent.Homogeneous.FibreGeneration

/-! # Local regularity on a homogeneous space at every point -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}
variable {A : CoordAlg K G} [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

/-- A function on the set of right cosets, written on the group. -/
def OnCosets (U : Subgroup G) (F : G → K) : Prop :=
  ∀ (x : G) (u : U), F (x * u.val) = F x

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K V] in
theorem OnCosets.span_ratio {F : G → K} (hF : OnCosets U F)
    (l m : Module.Dual K V) (w : V)
    (h : ∀ x, l (ρ x w) = m (ρ x w) * F x)
    (x : G) (v : V) (hv : v ∈ stabilizerSpan U ρ w) :
    l (ρ x v) = m (ρ x v) * F x := by
  let L := l.comp (ρ x) - F x • m.comp (ρ x)
  have he (z : V) : z ∈ LinearMap.ker L ↔ l (ρ x z) = m (ρ x z) * F x := by
    rw [LinearMap.mem_ker]
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      smul_eq_mul,sub_eq_zero,mul_comm (F x)]
  have hl : stabilizerSpan U ρ w ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    apply (he _).mpr
    simpa only [map_mul,mul_apply_eq_comp,hF x u] using h (x * u.val)
  exact (he _).mp (hl hv)

/-- A fraction of algebraic matrix coefficients constant on U-cosets
is locally regular in orbit coordinates wherever the chosen denominator
is nonzero. -/
theorem regular_coefficients (q : OrbitAlgebra U A B) (hρ : PolynomialAction B ρ)
    {F : G → K} (hF : OnCosets U F) (l m : Module.Dual K V) (w : V)
    (h : ∀ x, l (ρ x w) = m (ρ x w) * F x) (g : G) (hg : m (ρ g w) ≠ 0) :
    RegAt A F g := by
  obtain ⟨s,hs,he,hw⟩ := (span_stable U ρ w).prescribe q hρ g (span_contains U ρ w)
  refine ⟨⟨_,hs l⟩,⟨_,hs m⟩,?_,fun x ↦ ?_⟩
  · change m (s g) ≠ 0
    rwa [hw]
  change l (s x) = m (s x) * F x
  obtain ⟨v,hv,hx⟩ := he x
  rw [hx]
  exact hF.span_ratio l m w h x v hv

/-- Regularity downstairs can be tested upstairs at any one lift.
There is no choice of a rational section of the orbit map. -/
theorem regular_quotient (q : OrbitAlgebra U A B) {F : G → K}
    (hF : OnCosets U F) (g : G) : RegAt A F g ↔ RegAt B F g := by
  refine ⟨fun h ↦ h.mono q.sub,?_⟩
  rintro ⟨p,d,hd,h⟩
  obtain ⟨hfin,τ,w,l,m,hτ,he⟩ := joint_coefficients q.group p.property d.property
  exact regular_coefficients q hτ hF l m w
    (fun x ↦ by rw [(he x).1,(he x).2,h x]) g (by rwa [(he g).2])

theorem regular_parameter (q : OrbitAlgebra U A B) (c : GroupCoords C)
    {F : H × G → K} (hF : ∀ t x (u : U), F (t,x * u.val) = F (t,x)) (t : H) (g : G) :
    RegAt (productRing C A) F (t,g) ↔ RegAt (productRing C B) F (t,g) := by
  apply regular_quotient (q.parameter c)
  rintro ⟨t,x⟩ ⟨⟨h,u⟩,hh,hu⟩
  change h ∈ (⊥ : Subgroup H) at hh
  rw [Subgroup.mem_bot] at hh
  change F (t*h,x*u) = _
  rw [hh,mul_one]
  exact hF t x ⟨u,hu⟩

end BMSZ.Homogeneous
