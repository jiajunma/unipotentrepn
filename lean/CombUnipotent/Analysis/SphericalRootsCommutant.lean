import CombUnipotent.Analysis.SphericalRootsRowModel

/-! # Iwasawa factors of a centralizer element remain in the centralizer -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

variable {m n : ℕ} {o : Order R n} {P : Simple R}
    (M : C.MatrixModel G) (H : Seed C R) (Q : Lie.Basis H m) (hn : M.Native)

def involution := MulAut.conj (M.L:G)

omit [FiniteDimensional ℂ V] in
theorem involution_compact (k : M.compact) : involution M k = k := by
  change (M.L:G)*k*(M.L:G)⁻¹ = k
  rw [mul_inv_eq_iff_eq_mul]
  apply M.rep.injective
  rw [map_mul,map_mul,M.rep_L]
  exact Subtype.ext (LinearEquiv.ext ((M.mem_compact k).mp k.property).2)

omit [FiniteDimensional ℂ V] in
theorem involution_axis (t : Coord R.rank) :
    involution M (H.radial M t) = (H.radial M t)⁻¹ := by
  apply M.rep.injective
  change M.rep ((M.L:G)*_*(M.L:G)⁻¹) = _
  simp only [map_mul,map_inv,M.rep_L,Seed.radial,M.rep.apply_symm_apply,H.axis_inv]

omit [FiniteDimensional ℂ V] in
theorem involution_op (g : G) : op M (involution M g) = C.theta (op M g) := by
  have hh : op M M.L = C.L := by
    change (M.rep M.L).val.toLinearMap = _
    rw [M.rep_L]
    rfl
  have he : op M (involution M g) * op M M.L = op M M.L * op M g := by
    rw [← map_mul,← map_mul]
    change op M ((M.L:G)*g*(M.L:G)⁻¹*M.L) = _
    rw [inv_mul_cancel_right]
  rw [hh] at he
  ext x
  obtain ⟨y,rfl⟩ := Conjugacy.L_surj C x
  rw [C.theta_L]
  exact DFunLike.congr_fun he y

variable [IsTopologicalGroup G]

include Q in
theorem opposite {g : G} (hg : g ∈ (axis M H hn).N)
    (hh : involution M g ∈ (axis M H hn).N) : g = 1 := by
  let V := realization M H Q hn
  have he : involution M g = 1 := by
    apply V.separates hh (axis M H hn).N.one_mem
    rw [V.zero]
    ext i
    rcases i with (((i|i)|i)|i)
    · exact V.vanishes hh i
    · exact V.vanishes_reverse (reversal M H hn) hg i
    · exact V.center hh i
    · exact V.radial hh i
  exact (involution M).injective (he.trans (map_one _).symm)

include Q in
theorem central_n {z : G} (hz : z ∈ (axis M H hn).N) (k : M.compact) (t q : Coord R.rank)
    (he : Commute (H.radial M q) (z * H.radial M t * k)) :
    Commute (H.radial M q) z := by
  let A := axis M H hn
  let a := A.a q
  let b := z * A.a t
  let g := (k:G)*a*(k:G)⁻¹
  have h : a * (b*k) = b*k*a := he.eq
  have hg : g = b⁻¹ * a * b := by
    apply mul_right_cancel (b := (k:G))
    apply mul_left_cancel (a := b)
    simp only [g,mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one]
    simpa only [mul_assoc] using h.symm
  have hi : involution M g = g⁻¹ := by
    have ha : involution M a = a⁻¹ := involution_axis M H q
    unfold g
    rw [map_mul,map_mul,map_inv,involution_compact M k,ha,
      mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have hb : b ∈ A.B := A.prod_mem hz t
  have ha : a ∈ A.B := by simpa [a] using A.prod_mem A.N.one_mem q
  let r : A.B := ⟨g,hg.symm ▸ A.B.mul_mem (A.B.mul_mem (A.B.inv_mem hb) ha) hb⟩
  let s : A.B := ⟨a,ha⟩
  let y : A.B := ⟨b,hb⟩
  have hs : r = y⁻¹*s*y := Subtype.ext hg
  have hzero : A.H ((r*s⁻¹ : A.B):G) = 0 ∧ A.H ((r⁻¹*s : A.B):G) = 0 := by
    let T := (path M Q hn (order R)).chart (sorted R)
    change T.H (r*s⁻¹) = 0 ∧ T.H (r⁻¹*s) = 0
    simp only [hs,T.H_mul,T.H_inv]
    constructor <;> abel
  have hd : g * a⁻¹ = 1 := by
    apply opposite M H Q hn (Axis.of_zero _ hzero.1)
    change involution M (g * a⁻¹) ∈ _
    rw [map_mul,map_inv,hi,show involution M a = a⁻¹ from involution_axis M H _,inv_inv]
    exact Axis.of_zero _ hzero.2
  have h' : a*b = b*a := by
    rw [mul_inv_eq_one.mp hd,eq_comm] at hg
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hg
    exact hg
  change a * (z * A.a t) = z * A.a t * a at h'
  rw [mul_assoc z,(A.commute t q).eq,← mul_assoc,← mul_assoc] at h'
  exact mul_right_cancel h'

variable {H M} {D : Block o P} {E : Germ (axis M H hn) o}

include Q in
theorem decomposition (I : ANCoordinates (axis M H hn).B M.compact)
    (g : G) (hg : Commute (H.radial M P.wall) g) (D : Block o P)
    (E : Germ (axis M H hn) o) :
    ∃ y t, ∃ k : M.compact, g = D.u E y * H.radial M t * k := by
  let A := axis M H hn
  obtain ⟨z,hz,t,ht⟩ := A.read (I.β g).property
  change z * H.radial M t = (I.β g : G) at ht
  have he : z * H.radial M t * I.κ g = g := by rw [ht,I.reconstruct]
  have hc := central_n M H Q hn hz (I.κ g) t P.wall (by rwa [he])
  obtain ⟨x,hx⟩ := E.surjective ⟨z,hz⟩
  have h : E.u x = z := congrArg Subtype.val hx
  have hf : dilate (w o P.wall) x = x := by
    apply E.injective
    rw [← E.scale,h,mul_assoc,inv_mul_eq_iff_eq_mul]
    exact hc.symm.eq
  exact ⟨D.extract x,t,I.κ g,by rw [Block.u,D.read hf,h,he]⟩

theorem wall_action (r : M.compact) (hr : Block.Reflects (axis M H hn) P r)
    (x : Block.X P) : Commute (H.radial M P.wall) ((r:G) * D.u E x) := by
  have he := hr P.wall
  rw [Simple.reflect,P.wall_zero,zero_smul,sub_zero] at he
  have hy := D.invariant E x
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hy
  exact Commute.mul_right he hy.symm

end BMSZ.Analysis.Positive.ClassicalRoots.Native
