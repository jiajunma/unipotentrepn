import CombUnipotent.Analysis.SphericalRootsNegative

/-! # Constructing M times the negative root group -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K M : Subgroup G} {C : Triangular.Chart B (w o)}

structure Weyl (C : Triangular.Chart B (w o)) (K M : Subgroup G) where
  u : K
  reverse : ∃ v, (∀ i, 0 < w o v i) ∧
    ∀ s : ℝ, ray C s * (u : G) = u * (axis C (s • v))⁻¹
  compact : M ≤ K
  central : ∀ (m : M) (s : ℝ), ray C s * m = (m : G) * ray C s
  normal : M ≤ Subgroup.normalizer (negative C u : Set G)

namespace Weyl
variable (W : Weyl C K M)

def N := negative C W.u

def L : Subgroup G where
  carrier := (M : Set G) * (W.N : Set G)
  one_mem' := Set.mem_mul.mpr ⟨1,M.one_mem,1,W.N.one_mem,one_mul _⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨m,hm,a,ha,rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨l,hl,b,hb,rfl⟩ := Set.mem_mul.mp hh
    have he : l⁻¹*a*l ∈ W.N := by
      simpa only [N,inv_inv] using
        Subgroup.le_normalizer_iff.mp W.normal l⁻¹ (M.inv_mem hl) a ha
    exact Set.mem_mul.mpr ⟨m*l,M.mul_mem hm hl,_,W.N.mul_mem he hb,
      by simp only [mul_assoc,mul_inv_cancel_left]⟩
  inv_mem' := by
    intro g hg
    obtain ⟨m,hm,a,ha,rfl⟩ := Set.mem_mul.mp hg
    have he := Subgroup.le_normalizer_iff.mp W.normal m hm a⁻¹ (W.N.inv_mem ha)
    exact Set.mem_mul.mpr ⟨m⁻¹,M.inv_mem hm,_,he,
      by simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]⟩

def pair (p : M × Coord n) := (p.1 : G) * (opposite C W.u p.2)⁻¹

theorem mem (p : M × Coord n) : W.pair p ∈ W.L :=
  Set.mem_mul.mpr ⟨p.1,p.1.property,_,W.N.inv_mem
    ((negative_iff C _ _).mpr ⟨p.2,rfl⟩),rfl⟩

def product (p : M × Coord n) : W.L := ⟨W.pair p,W.mem p⟩

theorem surjective : Function.Surjective W.product := by
  rintro ⟨g,hg⟩
  obtain ⟨m,hm,y,hy,rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨x,hx⟩ := (negative_iff C W.u _).mp (W.N.inv_mem hy)
  refine ⟨(⟨m,hm⟩,x),Subtype.ext ?_⟩
  change m * (opposite C W.u x)⁻¹ = m*y
  rw [hx,inv_inv]

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace K]

theorem separate {m l x y : G} (hm : m ∈ M) (hl : l ∈ M) (hx : x ∈ W.N) (hy : y ∈ W.N)
    (h : m*x = l*y) : m = l := by
  have he : m⁻¹*l = x*y⁻¹ := by
    rw [eq_comm,eq_inv_mul_iff_mul_eq,← mul_assoc,h,mul_inv_cancel_right]
  have hv : m⁻¹*l ∈ W.N := he.symm ▸ W.N.mul_mem hx (W.N.inv_mem hy)
  exact inv_mul_eq_one.mp
    (negative_compact C W.u hv (W.compact (M.mul_mem (M.inv_mem hm) hl)))

theorem injective : Function.Injective W.product := by
  rintro ⟨m,x⟩ ⟨l,y⟩ h
  have he : (m : G) * (opposite C W.u x)⁻¹ = (l : G) * (opposite C W.u y)⁻¹ :=
    congrArg (Subtype.val : W.L → G) h
  have hm : m = l := Subtype.ext (W.separate m.property l.property
    (W.N.inv_mem ((negative_iff C _ _).mpr ⟨x,rfl⟩))
    (W.N.inv_mem ((negative_iff C _ _).mpr ⟨y,rfl⟩)) he)
  subst l
  exact Prod.ext rfl ((negative_closed C W.u).injective (inv_injective (mul_left_cancel he)))

omit [CompactSpace K] in
theorem continuous : Continuous W.product := by
  apply Continuous.subtype_mk
  exact (continuous_subtypeVal.comp continuous_fst).mul
    (((negative_closed C W.u).continuous.comp continuous_snd).inv)

omit [CompactSpace K] in
theorem proper [CompactSpace M] [SecondCountableTopology G] : IsProperMap W.product := by
  have : SecondCountableTopology W.L := Topology.IsInducing.subtypeVal.secondCountableTopology
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨W.continuous,fun U hu ↦ ?_⟩
  have hx : IsCompact ((fun p : W.L × M ↦ (p.1 : G)⁻¹ * p.2) '' (U ×ˢ Set.univ)) :=
    (hu.prod isCompact_univ).image
      ((continuous_subtypeVal.comp continuous_fst).inv.mul (continuous_subtypeVal.comp continuous_snd))
  have hv := (negative_closed C W.u).isCompact_preimage hx
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod hv)
    (hu.isClosed.preimage W.continuous) ?_
  rintro ⟨m,x⟩ h
  refine ⟨Set.mem_univ _,⟨(W.product (m,x),m),⟨h,Set.mem_univ _⟩,?_⟩⟩
  change ((m : G)*(opposite C W.u x)⁻¹)⁻¹*m = opposite C W.u x
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

end Weyl
end BMSZ.Analysis.Positive.ClassicalRoots
