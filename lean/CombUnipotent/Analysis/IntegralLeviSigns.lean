import CombUnipotent.Analysis.IntegralLeviDetect

/-! # Polynomial sign characters on all active Jordan ends -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}

variable {l : ℕ} {R : StringFamily C l} (H : Frame R)
  {i : Fin l} {v w : (R.M i).V}
  (hd : (R.M i).space.d = -1) (hv : (R.M i).space.S v = v)
  (hw : (R.M i).space.S w = -w) (he : (R.M i).space.B w v = 1)
open Graded.Levi

omit [FiniteDimensional ℂ V] in
theorem det_coordinate {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (L : Module.End ℂ V →ₗ[ℂ] Module.End ℂ W) :
    ∃ P : Poly V, ∀ p, ev p P = LinearMap.det (L p) := by
  let u := Module.finBasis ℂ W
  let f (i j : Fin (finrank ℂ W)) : Coordinate V :=
    Matrix.entryLinearMap ℂ ℂ i j ∘ₗ (LinearMap.toMatrix u u).toLinearMap ∘ₗ L
  let F (z : Coordinate V → ℂ) := Matrix.of fun i j ↦ z (f i j)
  obtain ⟨P,hP⟩ := Regular.Scalar.det (F := F) (fun i j ↦ Regular.Scalar.coord (f i j))
  refine ⟨P,fun p ↦ ?_⟩
  rw [← LinearMap.det_toMatrix u]
  exact hP (fun a ↦ a p)

theorem sign_square (hd : C.d = 1) (p : C.complexK) {a : ℂ} (ha : a = 1 ∨ a = -1) :
    gradeDet C p.val a ^ 2 = 1 := by
  let U := C.S.eigenspace a
  let A := C.B.restrict U
  have hr (x : U) (h : ∀ y, A x y = 0) : x = 0 := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨z,hz,hh⟩ := pick_dual (Module.End.mem_eigenspace_iff.mp x.prop) ha hn
    rw [hd,one_mul] at hz
    exact hh (h ⟨z,Module.End.mem_eigenspace_iff.mpr hz⟩)
  have hA : A.Nondegenerate := by
    refine ⟨hr,fun x h ↦ hr x (fun y ↦ ?_)⟩
    change C.B x.val y.val = 0
    rw [C.B_swap y.val x.val,show C.B y.val x.val = 0 from h y,mul_zero]
  rw [gradeDet,(grade_stable p a).det]
  exact sq_eq_one_iff.mpr (det_form A hA (fun _ _ ↦ Graded.Levi.isometry p _ _))

def factor_sign (i : Fin l) (a : ℂ) : isotropy C H.X →* ℂ :=
  (powerDet (R.M i).space a 1).comp ((Pi.evalMonoidHom _ i).comp H.retract)

omit [FiniteDimensional ℂ V] in
theorem factor_sign_grade (i : Fin l) (a : ℂ) (g : isotropy C H.X) :
    factor_sign H i a g = gradeDet (R.M i).space (H.retract g i).val a := by
  change gradeDet _ _ a ^ (1 : ℤ) = _
  rw [zpow_one]
  rfl

omit [FiniteDimensional ℂ V] in
theorem factor_sign_poly (i : Fin l) (a : ℂ) : AlgebraicOn (factor_sign H i a) := by
  let U := (R.M i).space.S.eigenspace a
  obtain ⟨π,hπ⟩ := LinearMap.exists_extend (LinearMap.id : U →ₗ[ℂ] U)
  let L : Module.End ℂ V →ₗ[ℂ] Module.End ℂ U :=
    { toFun A := π ∘ₗ H.entry i ∘ₗ A ∘ₗ H.incl i ∘ₗ U.subtype
      map_add' A B := by ext v; simp
      map_smul' r A := by ext v; simp }
  obtain ⟨P,hP⟩ := det_coordinate L
  refine ⟨P,fun g ↦ ?_⟩
  rw [factor_sign_grade,gradeDet,(grade_stable _ _).det,hP]
  congr 1
  apply LinearMap.ext
  intro v
  exact (LinearMap.congr_fun hπ ((grade_stable (H.retract g i) a).auto v)).symm

theorem active_sign (hr : Realizes C b) (hx : x ∈ C.p) (hn : IsNilpotent x)
    (j : ℕ × ℂ) (hj : RowActive C x j) :
    ∃ A : isotropy C x →* ℂ, AlgebraicOn A ∧ (∀ g, A g ^ 2 = 1) ∧
      ∀ g, A g = row C x g.val j.1 j.2 := by
  obtain ⟨l,R,H,rfl⟩ := frame_at hr hx hn
  obtain ⟨hd,_,ha,hp⟩ := hj
  have h : j.1 < l := by
    by_contra! h
    rw [vacant (pow_eq_zero_of_le h H.power)] at hp
    exact (lt_irrefl _ hp)
  let i : Fin l := ⟨j.1,h⟩
  have hd' : (R.M i).space.d = 1 := by
    rw [← R.d,hd]
    change (-1 : ℂ)^j.1 * (-1)^j.1 = 1
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  refine ⟨_,factor_sign_poly H i j.2,fun g ↦ ?_,fun g ↦ ?_⟩
  · rw [factor_sign_grade,sign_square hd' _ ha]
  rw [factor_sign_grade]
  exact (H.row_proj g.prop.1 g.prop.2 i j.2).symm

end BMSZ.Analysis.SectionTen.Moment.Cycle
