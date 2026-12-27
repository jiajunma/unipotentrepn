import CombUnipotent.Analysis.SphericalRootsPresentation

/-! # Density from elementary rank-one elimination, with no Bruhat decomposition -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

/-- An elementary nonzero pivot, with the opposite rank-one subgroup
included in the negative unipotent subgroup for the chosen long element. -/
structure Pivot (C : Triangular.Chart B (w o)) (u : K) where
  root : Factor C K
  opposite : ∀ x, (root.w : G) * root.u x * (root.w : G)⁻¹ ∈ negative C u
  gauss : ∀ x, x ≠ 0 → ∃ (b : B) (m : compactPart C K), ∃ y,
    (root.w : G) * root.u x =
      (b : G) * ((m : G) * ((root.w : G) * root.u y * (root.w : G)⁻¹))

omit [TopologicalSpace G] in
theorem cell_translate {x : G} (hx : x ∈ cell B L) (b : B) (l : L) :
    (b : G) * x * l ∈ cell B L := by
  obtain ⟨c,p,rfl⟩ := (cell_iff _ _ _).mp hx
  exact (cell_iff _ _ _).mpr ⟨b*c,l⁻¹*p,by
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc]⟩

omit [TopologicalSpace G] in
theorem cell_unit (B L : Subgroup G) : (1:G) ∈ cell B L :=
  (cell_iff _ _ _).mpr ⟨1,1,by simp⟩

variable [IsTopologicalGroup G] [T2Space G]
  {u : K} (h : Reverses C u)
  (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G))

namespace Pivot
variable (p : Pivot C u)

theorem unit (x) (hx : x ≠ 0) :
    (p.root.w : G) * p.root.u x ∈ cell B (Weyl.canonical u h hn).L := by
  obtain ⟨b,m,y,he⟩ := p.gauss x hx
  have hl : (m : G) * ((p.root.w : G) * p.root.u y * (p.root.w : G)⁻¹) ∈
      (Weyl.canonical u h hn).L :=
    Set.mem_mul.mpr ⟨m,m.property,_,p.opposite y,rfl⟩
  rw [he]
  exact (cell_iff _ _ _).mpr ⟨b,(⟨_,hl⟩ : (Weyl.canonical u h hn).L)⁻¹,
    by rw [Subgroup.coe_inv,inv_inv]⟩

theorem approach (x) :
    (p.root.w : G) * p.root.u x ∈ closure (cell B (Weyl.canonical u h hn).L) := by
  let X := Shell.Space p.root.root.m p.root.root.n
  have : Nonempty (Fin p.root.root.m) := ⟨⟨0,p.root.root.m_pos⟩⟩
  have hne : Nontrivial X := by unfold X Shell.Space Coord; infer_instance
  have hd := dense_compl_singleton (0 : X)
  have hc : Continuous (fun x : X ↦ (p.root.w : G) * p.root.u x) :=
    continuous_const.mul (continuous_subtypeVal.comp p.root.cont)
  exact Set.MapsTo.closure (fun z hz ↦ p.unit h hn z hz) hc (hd x)

theorem move : Set.MapsTo (fun g ↦ (p.root.w : G) * g)
    (cell B (Weyl.canonical u h hn).L) (closure (cell B (Weyl.canonical u h hn).L)) := by
  intro g hg
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hg
  obtain ⟨y,hy⟩ := p.root.motion b
  obtain ⟨c,_,he⟩ := hy 0
  rw [p.root.zero,Subgroup.coe_one,mul_one] at he
  dsimp only
  rw [← mul_assoc,he,mul_assoc (c : G)]
  have ht : Set.MapsTo (fun z : G ↦ (c : G) * z * (l : G)⁻¹)
      (cell B (Weyl.canonical u h hn).L) (cell B (Weyl.canonical u h hn).L) :=
    fun _ hz ↦ cell_translate hz c l⁻¹
  rw [← mul_assoc]
  exact ht.closure (by fun_prop) (p.approach h hn _)

end Pivot
end BMSZ.Analysis.Positive.ClassicalRoots
