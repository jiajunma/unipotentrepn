import CombUnipotent.Analysis.SphericalRootsBK

/-! # Rank-one words before the global Iwasawa factorization -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Topology Bruhat
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

namespace Raw

def dim : List (Letter C K) → ℕ
  | [] => 0
  | p :: ps => dim ps + (p.factor.root.m + p.factor.root.n)

def eval : (ps : List (Letter C K)) → Coord (dim ps) → G
  | [], _ => 1
  | p :: ps, x =>
    let y := Word.partition (dim ps) p.factor.root.m p.factor.root.n x
    (p.factor.w : G) * p.factor.u y.2 * eval ps y.1

omit [TopologicalSpace G] in
theorem split_iff (B K : Subgroup G) (x : G) :
    x ∈ (B : Set G) * (K : Set G) ↔ ∃ b : B, ∃ k : K, (b : G) * k = x := by
  rw [Set.mem_mul]
  exact ⟨fun ⟨b,hb,k,hk,he⟩ ↦ ⟨⟨b,hb⟩,⟨k,hk⟩,he⟩,
    fun ⟨b,k,he⟩ ↦ ⟨b,b.property,k,k.property,he⟩⟩

theorem step (p : Letter C K) (x : Shell.Space p.factor.root.m p.factor.root.n)
    {g : G} (hg : g ∈ (B : Set G) * (K : Set G)) :
    (p.factor.w : G) * p.factor.u x * g ∈ (B : Set G) * (K : Set G) := by
  obtain ⟨b,k,rfl⟩ := (split_iff _ _ _).mp hg
  obtain ⟨y,hy⟩ := p.factor.motion b
  obtain ⟨q,_,he⟩ := hy x
  obtain ⟨c,l,_,_,hc⟩ := p.slice.decomp
    (p.factor.translate y (Shell.shrink (p.factor.root.α (C.H b)) x))
  refine (split_iff _ _ _).mpr ⟨q*c,l*k,?_⟩
  rw [← mul_assoc _ (b : G),he,hc,Subgroup.coe_mul,Subgroup.coe_mul]
  simp only [mul_assoc]

theorem product (ps : List (Letter C K)) (x : Coord (dim ps)) :
    eval ps x ∈ (B : Set G) * (K : Set G) := by
  induction ps with
  | nil => exact (split_iff _ _ _).mpr ⟨1,1,one_mul _⟩
  | cons p ps ih => exact step p _ (ih _)

end Raw

/-- Weyl product identity on the opposite chart. Its statement uses
only the individual rank-one factorizations in the letters. -/
structure RawWord (O : Opposite C K M L) where
  factors : List (Letter C K)
  perm : Fin (Raw.dim factors) ≃ Fin n
  relation : ∀ x, Raw.eval factors x * (O.longest : G)⁻¹ =
    O.element (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) perm x)

namespace RawWord
variable {O : Opposite C K M L} (W : RawWord O)

include W in
theorem opposite_mem (x : Coord n) : O.element x ∈ (B : Set G) * (K : Set G) := by
  obtain ⟨v,rfl⟩ := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) W.perm).surjective x
  rw [← W.relation]
  obtain ⟨b,k,h⟩ := (Raw.split_iff _ _ _).mp (Raw.product W.factors v)
  exact (Raw.split_iff _ _ _).mpr ⟨b,k*O.longest⁻¹,by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,h]⟩

include W in
theorem subset : cell B L ⊆ (B : Set G) * (K : Set G) := by
  intro x hx
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hx
  obtain ⟨⟨m,v⟩,rfl⟩ := O.split.surjective l
  obtain ⟨c,k,h⟩ := (Raw.split_iff _ _ _).mp (W.opposite_mem v)
  refine (Raw.split_iff _ _ _).mpr ⟨b*c,k*(⟨m,O.compact m.property⟩ : K)⁻¹,?_⟩
  rw [O.read,mul_inv_rev,inv_inv,← Opposite.element,← h,Subgroup.coe_mul,Subgroup.coe_mul,
    Subgroup.coe_inv]
  simp only [mul_assoc]

def iwasawa [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace K]
    (hd : Dense (cell B L)) : ANCoordinates B K :=
  C.iwasawa (hd.mono W.subset)

end RawWord
end BMSZ.Analysis.Positive.ClassicalRoots
