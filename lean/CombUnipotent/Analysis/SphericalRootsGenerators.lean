import CombUnipotent.Analysis.SphericalRootsDegree

/-! # Choosing the scale of the two blocks in the trace basis -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

def coeff := sqrt (massFactor P)

def coeff₂ := sqrt (massFactor P / 4)

def place : Block (order R) P :=
  P.block _ (sqrt_pos.mpr (massFactor_pos P)).ne'
    (sqrt_pos.mpr (div_pos (massFactor_pos P) (by norm_num : (0:ℝ)<4))).ne'

theorem placed (x : Block.X P) :
    (∑ i, (place P).e x i ^ 2) = massFactor P * (∑ i, x.1 i ^ 2) +
      massFactor P / 4 * ∑ i, x.2 i ^ 2 := by
  let o := order R
  have hf : (place P).e x = P.fill o (coeff P) (coeff₂ P) x := rfl
  rw [hf]
  let F := fun i ↦ (P.fill o (coeff P) (coeff₂ P) x i)^2
  have he : ∑ i : P.active o, F i.val = ∑ i, F i := by
    have hh := Finset.sum_subtype_eq_sum_filter (p := fun i ↦ w o (P.reflect (height R)) i < 0) (s := Finset.univ) F
    rw [Finset.subtype_univ] at hh
    rw [hh]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i hi h' ↦ ?_)
    have hh : ¬ w o (P.reflect (height R)) i < 0 :=
      fun hi' ↦ h' (Finset.mem_filter.mpr ⟨hi,hi'⟩)
    have hz : P.fill o (coeff P) (coeff₂ P) x i = 0 := by
      change (if hj : w o (P.reflect (height R)) i < 0 then
        P.row (coeff P) (coeff₂ P) (P.enum o ⟨i,hj⟩) else 0) x = _
      rw [dite_eq_right hh]
      rfl
    simp [F,hz]
  have hd : (∑ i : P.active o, F i.val) =
      ∑ j : P.Indices, (P.row (coeff P) (coeff₂ P) j x)^2 := by
    rw [← (P.enum o).sum_comp]
    simp only [F,P.fill_entry]
  rw [← he,hd,Fintype.sum_sum_type]
  change (∑ i, (coeff P * x.1 i)^2) + (∑ i, (coeff₂ P * x.2 i)^2) = _
  simp only [mul_pow,← Finset.mul_sum,coeff,coeff₂,sq_sqrt (massFactor_pos P).le,
    sq_sqrt (div_nonneg (massFactor_pos P).le (by norm_num : (0:ℝ) ≤ 4))]

def root (x : Block.X P) : Module.End ℂ V :=
  ((basis h).e (positive _ (order R) ((place P).e x))).val

theorem root_real (x : Block.X P) : root h P x ∈ real C :=
  ((basis h).e _).property

theorem root_norm (x : Block.X P) :
    hs C R (root h P x) (root h P x) =
      massFactor P * (∑ i, x.1 i ^ 2) + massFactor P / 4 * ∑ i, x.2 i ^ 2 := by
  rw [root,basis,h.orthonormal_hs,← placed]
  simp [Tangent.Space,positive,Fintype.sum_sum_type,sq]
  exact (order R).symm.sum_comp (fun i ↦ (place P).e x i * (place P).e x i)

theorem root_scale (x : Block.X P) (t : Coord R.rank) :
    root h P x * h.seed.scale t =
      h.seed.scale t * root h P (Shell.shrink (P.α t) x) := by
  rw [root,root,(basis h).weights,positive_weight,(place P).scale]

theorem root_smul (x : Block.X P) (r : ℝ) :
    root h P (r • x) = (r:ℂ) • root h P x := by
  rw [root,root,map_smul,map_smul,map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ r _).symm

theorem root_add (x : Block.X P) : root h P x = root h P (x.1,0) + root h P (0,x.2) := by
  have he : (x.1,0) + (0,x.2) = x := by simp
  conv_lhs => rw [← he]
  rw [root,map_add,map_add,map_add]
  rfl

theorem root_degree {x : Block.X P} (d : ℝ)
    (hd : ∀ t : ℝ, Shell.shrink t x = exp (-(d*t)) • x) : Deg h.seed P d (C.theta (root h P x)) := by
  have he : Deg h.seed P (-d) (root h P x) := by
    intro t
    rw [root_scale,hd,root_smul,mul_smul_comm,← neg_mul]
  simpa only [neg_neg] using he.theta

theorem horizontal (x : Coord P.m) : Deg h.seed P 1 (C.theta (root h P (x,0))) :=
  root_degree h P _ (fun t ↦ by rw [Block.expand,one_mul]; simp)

theorem vertical (x : Coord P.n) : Deg h.seed P 2 (C.theta (root h P (0,x))) :=
  root_degree h P _ (fun t ↦ by rw [Block.expand]; simp)

theorem root_bracket {X : Module.End ℂ V} (d b : ℝ) (hd : Deg h.seed P d X)
    (hr : X ∈ real C) (hm : d * hs C R X X = massFactor P * b) :
    X * C.theta X - C.theta X * X = (b:ℂ) • gen h.seed P.v := by
  have hh := coroot P hr hd (fun t ↦ by rw [map_neg,mul_neg]) (d / massFactor P)
    (fun t ↦ by rw [← metric]; field_simp [(massFactor_pos P).ne']) h.small (Lie.positive h.seed h)
  rw [div_mul_eq_mul_div,hm,mul_div_cancel_left₀ _ (massFactor_pos P).ne'] at hh
  exact hh.trans (IsScalarTower.algebraMap_smul ℂ b _).symm

theorem horizontal_bracket (x : Coord P.m) :
    let X := C.theta (root h P (x,0))
    X * C.theta X - C.theta X * X = ((∑ i, x i ^ 2:ℝ):ℂ) • gen h.seed P.v :=
  root_bracket h P _ _ (horizontal h P x) (theta_real (root_real h P _)) (by simp [hs_theta,root_norm])

theorem vertical_bracket (x : Coord P.n) :
    let Z := C.theta (root h P (0,x))
    Z * C.theta Z - C.theta Z * Z = (((∑ i, x i ^ 2)/2:ℝ):ℂ) • gen h.seed P.v :=
  root_bracket h P _ _ (vertical h P x) (theta_real (root_real h P _)) (by simp [hs_theta,root_norm];ring)

end BMSZ.Analysis.Positive.ClassicalRoots.Native
