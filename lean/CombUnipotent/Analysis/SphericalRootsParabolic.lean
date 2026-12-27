import CombUnipotent.Analysis.SphericalRootsCentralizer

/-! # From the usual parabolic double coset to the opposite cell -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Bruhat Topology
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K M : Subgroup G} {C : Triangular.Chart B (w o)}

theorem Raw.axes (ps : List (Letter C K)) :
    ∃ x, eval ps x ∈ K ∧ ∀ t, ∃ s, eval ps x * axis C t = axis C s * eval ps x := by
  induction ps with
  | nil => exact ⟨0,K.one_mem,fun t ↦ ⟨t,by rw [eval,one_mul,mul_one]⟩⟩
  | cons p ps ih =>
    obtain ⟨y,hk,ha⟩ := ih
    let q := Word.partition (dim ps) p.factor.root.m p.factor.root.n
    let x := q.symm (y,0)
    have he : eval (p::ps) x = (p.factor.w : G) * eval ps y := by
      let f := fun v : Coord (dim ps) × Shell.Space p.factor.root.m p.factor.root.n ↦
        (p.factor.w : G) * p.factor.u v.2 * eval ps v.1
      change f (q (q.symm _)) = _
      rw [q.apply_symm_apply]
      simp only [f,p.factor.zero,Subgroup.coe_one,mul_one]
    refine ⟨x,he.symm ▸ K.mul_mem p.factor.w.property hk,fun t ↦ ?_⟩
    obtain ⟨a,h⟩ := ha t
    exact ⟨p.factor.root.reflect a,by rw [he,mul_assoc,h,← mul_assoc,← mul_assoc,
      p.factor.reflect,p.factor.root.involutive]⟩

def parabolic (C : Triangular.Chart B (w o)) (K : Subgroup G) : Set G :=
  (B : Set G) * (compactPart C K : Set G)

def bigCell (C : Triangular.Chart B (w o)) (u : K) : Set G :=
  (parabolic C K * {(u : G)}) * parabolic C K

variable [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace K]

namespace RawWord
variable [CompactSpace M] {W : Weyl C K M} (Q : RawWord W.data)

include Q in
theorem axes (t : Coord R.rank) : ∃ s, (W.u : G) * axis C t = axis C s * W.u := by
  obtain ⟨x,hk,h⟩ := Raw.axes Q.factors
  have he : Raw.eval Q.factors x * (W.u : G)⁻¹ = 1 := by
    refine negative_compact C W.u ?_ (K.mul_mem hk (K.inv_mem W.u.property))
    exact (negative_iff C _ _).mpr ⟨_,(Q.relation x).symm⟩
  rw [mul_inv_eq_one.mp he] at h
  exact h t

end RawWord

namespace Reverses
variable {u : K} (h : Reverses C u)
    (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G))
    (Q : RawWord (Weyl.canonical u h hn).data)

include h hn in
omit [SecondCountableTopology G] [CompactSpace K] [T2Space G] [IsTopologicalGroup G] in
theorem slide {m c p : G} (hm : m ∈ compactPart C K)
    (hc : c ∈ B) (hp : p ∈ compactPart C K) :
    ∃ b : B, ∃ d ∈ compactPart C K, m * (u : G) * (c*p) = (u : G) * b * d := by
  have he := h.inv_compact hm
  refine ⟨⟨_,Subgroup.le_normalizer_iff.mp hn _ he c hc⟩,(u : G)⁻¹*m*u*p,
    (compactPart C K).mul_mem he hp,?_⟩
  change m * (u : G) * (c*p) = (u : G) * ((u : G)⁻¹*m*u*c*((u : G)⁻¹*m*u)⁻¹) * _
  simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_rev,inv_inv]

include Q in
theorem factor (c : B) {p b : G} (hb : b ∈ B) (hp : p ∈ compactPart C K) :
    b * ((u : G) * c * p) ∈ (fun z ↦ z * (u : G)) '' cell B (Weyl.canonical u h hn).L := by
  obtain ⟨s,hs⟩ := Q.axes (C.H c)
  change (u : G) * (C.axis (C.H c) : G) = (C.axis s : G) * u at hs
  let v := (C.axis (C.H c))⁻¹ * c
  have hv : C.H v = 0 := by simp only [v,C.H_mul,C.H_inv,C.H_axis,neg_add_cancel]
  have hx : (u : G) * v * (u : G)⁻¹ ∈ negative C u := ⟨v,hv,rfl⟩
  rw [Weyl.big]
  refine ⟨_,Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨_,B.mul_mem hb (C.axis s).property,_,hx,rfl⟩,
    _,h.on_compact hp,rfl⟩,?_⟩
  change b * (C.axis s : G) * ((u : G) * v * (u : G)⁻¹) * ((u : G)*p*(u : G)⁻¹) * u = _
  rw [mul_assoc b,← mul_assoc (C.axis s : G),← mul_assoc (C.axis s : G),← hs]
  simp only [v,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left,
    inv_mul_cancel_left,inv_mul_cancel,mul_one]

include Q in
theorem into :
    bigCell C u ⊆ (fun z ↦ z * (u : G)) '' cell B (Weyl.canonical u h hn).L := by
  intro x hx
  obtain ⟨_,hl,_,hr,rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨_,ha,_,hu,rfl⟩ := Set.mem_mul.mp hl
  obtain ⟨b,hb,m,hm,rfl⟩ := Set.mem_mul.mp ha
  obtain ⟨c,hc,p,hp,rfl⟩ := Set.mem_mul.mp hr
  obtain ⟨d,q,hq,he⟩ := h.slide hn hm hc hp
  rw [Set.mem_singleton_iff.mp hu,mul_assoc b,mul_assoc b,he]
  exact h.factor hn Q d hb hq

include Q in
theorem image :
    bigCell C u = (fun z ↦ z * (u : G)) '' cell B (Weyl.canonical u h hn).L := by
  refine Set.Subset.antisymm (h.into hn Q) ?_
  rw [Weyl.big]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨_,he,m,hm,rfl⟩ := Set.mem_mul.mp hz
  obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_mul.mp he
  obtain ⟨v,rfl⟩ := (negative_iff C u x).mp hx
  have hB : b ∈ parabolic C K := Set.mem_mul.mpr ⟨b,hb,1,(compactPart C K).one_mem,mul_one b⟩
  refine Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨b,hB,u,rfl,rfl⟩,
    _,Set.mem_mul.mpr ⟨_,(C.split (0,v)).property,_,h.inv_compact hm,rfl⟩,?_⟩
  simp only [opposite,mul_assoc]

include Q in
theorem dense (hd : Dense (bigCell C u)) :
    Dense (cell B (Weyl.canonical u h hn).L) := by
  rw [h.image hn Q] at hd
  intro x
  rw [mem_closure_iff]
  intro V ho hx
  obtain ⟨y,⟨z,hz,rfl⟩,hy⟩ := hd.exists_mem_open
    (ho.preimage (show Continuous (fun z : G ↦ z * (u : G)⁻¹) by fun_prop))
    ⟨x * u,by simpa using hx⟩
  exact ⟨z,by simpa using hy,hz⟩

end Reverses
end BMSZ.Analysis.Positive.ClassicalRoots
