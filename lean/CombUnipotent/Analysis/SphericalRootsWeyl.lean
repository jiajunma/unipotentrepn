import CombUnipotent.Analysis.SphericalRootsSemidirect

/-! # Quotient law for the opposite subgroup and the triangular big cell -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Weyl
open RootDensity Topology
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] {B K M : Subgroup G} {C : Triangular.Chart B (w o)}
  [CompactSpace K] [CompactSpace M] (W : Weyl C K M)

def split : (M × Coord n) ≃ₜ W.L :=
  (Equiv.ofBijective W.product ⟨W.injective,W.surjective⟩).toHomeomorphOfContinuousClosed
    W.continuous W.proper.isClosedMap

theorem read (l : W.L) :
    ∃ x ∈ W.N, ((W.split.symm l).1 : G) * x = l := by
  obtain ⟨⟨m,y⟩,rfl⟩ := W.split.surjective l
  rw [W.split.symm_apply_apply]
  exact ⟨_,W.N.inv_mem ((negative_iff C _ _).mpr ⟨y,rfl⟩),rfl⟩

theorem quotient (l p : W.L) : (W.split.symm (l*p)).1 =
    (W.split.symm l).1 * (W.split.symm p).1 := by
  obtain ⟨x,hx,hl⟩ := W.read l
  obtain ⟨y,hy,hp⟩ := W.read p
  obtain ⟨z,hz,he⟩ := W.read (l*p)
  let m := (W.split.symm l).1
  let k := (W.split.symm p).1
  have h : (k : G)⁻¹ * x * k ∈ W.N := by
    simpa only [N,inv_inv] using
      Subgroup.le_normalizer_iff.mp W.normal _ (M.inv_mem k.property) _ hx
  apply Subtype.ext
  apply W.separate (W.split.symm (l*p)).1.property (M.mul_mem m.property k.property)
    hz (W.N.mul_mem h hy)
  rw [he,Subgroup.coe_mul,← hl,← hp]
  change (m : G)*x*((k : G)*y) = ((m : G)*k)*((k : G)⁻¹*x*k*y)
  simp only [mul_assoc,mul_inv_cancel_left]

def data : Opposite C K M W.L where
  longest := W.u
  reverse := W.reverse
  compact := W.compact
  central := W.central
  split := W.split
  read _ _ := rfl
  quotient := W.quotient

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace K]
    [CompactSpace M] in
theorem big : cell B W.L = ((B : Set G) * (W.N : Set G)) * (M : Set G) := by
  ext g
  rw [cell_iff]
  constructor
  · rintro ⟨b,⟨l,hl⟩,rfl⟩
    obtain ⟨m,hm,x,hx,rfl⟩ := Set.mem_mul.mp hl
    change (b : G) * (m*x)⁻¹ ∈ _
    rw [mul_inv_rev,← mul_assoc]
    exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨b,b.property,_,W.N.inv_mem hx,rfl⟩,
      _,M.inv_mem hm,rfl⟩
  · intro h
    obtain ⟨_,hh,m,hm,rfl⟩ := Set.mem_mul.mp h
    obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_mul.mp hh
    refine ⟨⟨b,hb⟩,⟨m⁻¹*x⁻¹,Set.mem_mul.mpr ⟨_,M.inv_mem hm,_,W.N.inv_mem hx,rfl⟩⟩,?_⟩
    change b*(m⁻¹*x⁻¹)⁻¹ = b*x*m
    rw [mul_inv_rev,inv_inv,inv_inv,mul_assoc]

end BMSZ.Analysis.Positive.ClassicalRoots.Weyl
