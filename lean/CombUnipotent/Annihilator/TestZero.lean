import CombUnipotent.Annihilator.RegularMatch

/-! # A test supported on a surviving column factors through evaluation -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

theorem SeparatingRows.combine_zero {G F L V : Type} [Fintype G] [Fintype L]
    [AddCommGroup V] [Module ℂ V] {w : F → L → ℂ} (h : SeparatingRows w)
    (i : G → L) (v : G → V) (e : ∀ f, ∑ g, w f (i g) • v g = 0)
    (d : L → ℂ) : ∑ g, d (i g) • v g = 0 := by
  have row (y : L) : ∑ g, (if i g = y then (1 : ℂ) else 0) • v g = 0 := by
    obtain ⟨n,b,a,ha⟩ := h y
    simp_rw [← ha,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,e,smul_zero,Finset.sum_const_zero]
  have he (g : G) : d (i g) • v g =
      ∑ y, d y • ((if i g = y then (1 : ℂ) else 0) • v g) := by
    simp [ite_smul]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum,row,smul_zero,Finset.sum_const_zero]

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {M : J → Fibre D.U}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]
    (U : Products T M) (live : ∀ j, Nontrivial (M j).V)

include live C in
theorem full_zero [Fintype (Q.stabilizer lam)] {q : Q.Q} {s : Finset Q.Q}
    (hs : Points lam q s) (x : Coh (U.system c.χ lam)) (hx : x.val q = 0) (y : s) :
    Z.testAt c lam (q := q) U y x = 0 := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨p,hp,_,sep⟩ := Q.auxiliary lam R.root_geometry q
  rw [U.regular_zero c lam live hp,Z.testAt_val]
  refine (hs.separate_rows C.orbits sep).combine_zero hs.index
    (fun g ↦ x.val ((Q.action lam).act g⁻¹ p)) ?_
    (fun z ↦ ((Z.factors (lam+z.val.val)).count (Z.pointLabel lam y) : ℂ))
  intro f
  have he := U.project_tensor c lam R.root_geometry A.centre.2 live q p hp f x
  rw [hx,map_zero,map_zero] at he
  exact he.symm

variable [H : BMSZ.LocalAssumptions.HighestCharacters Z]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]
    [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    [Fintype (R.integralGroup lam)]

include live C H N W in
theorem test_zero {q : Q.Q} (hd : R.DominantWeight (lam+q.val))
    (x : Coh (U.system c.χ lam)) (hx : x.val q = 0)
    (v : R.integralGroup lam)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _)) :
    Z.integralTest P c lam U v.val x = 0 := by
  have := R.root_geometry.finite
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := Points.exists_points Q lam q
  rw [Z.integral_test P c lam U hs hd v hv]
  exact Z.full_zero c lam U live hs x hx _

end Standards
end BMSZ.Counting.Continuation.AV
