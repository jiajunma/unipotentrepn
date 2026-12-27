import CombUnipotent.Analysis.SphericalRootsSign

/-! # Every component has a compact representative preserving the positive frame -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  {t q : Coord R.rank}

variable [FiniteDimensional ℂ V] {M : C.MatrixModel G} {k : M.compact}

theorem Critical.radial (he : Critical M R (gen H q) (turn M k (gen H q)))
    (hq : q ∈ Polar.ordered R \ walls R) (h : Matched C R) :
    ∃ t, turn M k (gen H q) = gen H t ∧ ∀ i : R.Positive, 0 ≤ R.rootVal t i := by
  have hn : gen H q ∈ noncompact C := ⟨gen_real H q,gen_theta H q⟩
  have hh := turn_split M k hn
  have hx : bracket H q (turn M k (gen H q)) = 0 := he.commutes hh hn
  let U := Lie.positive H h
  obtain ⟨v,hv⟩ := central_ray hh (acts_zero_of_bracket hq.2 hx) h.small U
  rw [hv] at he
  exact ⟨v,hv,fun a ↦ he.positive U a (root_pos R hq a)⟩

theorem exp_gen (H : Seed C R) (t : Coord R.rank) :
    ex (matrices C) (gen H t) = H.scale t := by
  apply H.D.b.ext
  intro i
  rw [ex_scalar _ _ _ _ (gen_basis H t i),H.scale_basis]
  rfl

theorem turn_gen (he : turn M k (gen H q) = gen H t) :
    (k:G)⁻¹ * H.radial M q = H.radial M t * (k:G)⁻¹ := by
  have hh : turn M k (H.scale q) = H.scale t := by
    rw [← exp_gen,← exp_gen,← he]
    exact Lie.compare (matrices C) ((turn M k).toLinearMap.restrictScalars ℝ)
      LinearMap.id _ _ (fun i ↦ map_pow (turn M k) (gen H q) i)
  rw [← Lie.Basis.op_radial M H,← Lie.Basis.op_radial M H,turn_op] at hh
  exact (mul_inv_eq_iff_eq_mul.mpr (op_injective M hh).symm).symm

theorem matrix_flag {n z : ℕ} (o : Order R n)
    {X : Full n z}
    (hq : ∀ i : R.Positive, 0 < R.rootVal q i)
    (ht : ∀ i : R.Positive, 0 ≤ R.rootVal t i)
    (he : X * Matrix.diagonal (fun i ↦ exp (ambient o z q i)) =
      Matrix.diagonal (fun i ↦ exp (ambient o z t i)) * X) :
    Preserves X := by
  intro i j
  have hi := congrArg (fun Y : Full n z ↦ Y (.inr i) (.inl j)) he
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at hi
  by_contra hz
  rw [mul_comm] at hi
  have hd := exp_injective (mul_right_cancel₀ hz hi)
  have hp : 0 < ambient o z q (.inl j) := hq _
  have hn : ambient o z t (.inr i) ≤ 0 := by
    cases i with
    | inl i => exact neg_nonpos.mpr (ht _)
    | inr _ => exact le_rfl
  exact hn.not_gt (hd ▸ hp)

theorem central_compact (h : Matched C R) (hn : M.Native)
    (he : turn M k (gen h.seed q) = gen h.seed t)
    (hq : ∀ i : R.Positive, 0 < R.rootVal q i)
    (ht : ∀ i : R.Positive, 0 ≤ R.rootVal t i) (r : ℝ) :
    Commute (h.seed.radial M (r • height R)) (k:G) := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R h.fits)
  let P := adapted M (basis h) hn (h.orthogonalFrame h.seed M hn)
  let D : Directions ((basis h).frame M hn) (axis M h.seed hn).a := P.directions
  let o := order R
  have ha := congrArg (D.representation o) (turn_gen he)
  change D.representation o ((k:G)⁻¹ * (axis M h.seed hn).a q) =
      D.representation o ((axis M h.seed hn).a t * (k:G)⁻¹) at ha
  rw [map_mul,map_mul,D.diagonal,D.diagonal] at ha
  have hp := matrix_flag o hq ht ha
  have hb := hp.inverse (Y := D.representation o k) (by rw [← map_mul,mul_inv_cancel,map_one])
  have hc := D.central P.orthogonal k hb r
  exact (mul_inv_eq_iff_eq_mul.mp hc).symm

variable [IsTopologicalGroup G]

theorem components (h : Matched C R) (hn : M.Native) : Components (M := M) h := by
  intro S hc hs
  obtain ⟨q,hq⟩ := regular_nonempty R
  obtain ⟨k,hk,he⟩ := maximizer h hn (gen h.seed q) hc hs
  obtain ⟨t,ht,hp⟩ := he.radial hq h
  exact ⟨k,hk,central_compact h hn ht (root_pos R hq) hp⟩

variable [T2Space G]

/-- All spherical and Haar data for a matched native matrix model. -/
def setup (h : Matched C R) (hn : M.Native) : Setup M R :=
  ofComponents h hn (components h hn)


end BMSZ.Analysis.Positive.ClassicalRoots.Native
