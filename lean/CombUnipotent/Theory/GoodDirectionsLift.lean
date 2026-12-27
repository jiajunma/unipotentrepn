import CombUnipotent.Theory.GoodDirectionsUnique

/-! # Exponentiation and lifting of every real skew endomorphism -/

noncomputable section

namespace BMSZ.Theory.GoodDirections
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open Analysis.OpenCell.Compact
open GoodDifferential
open Analysis.Polar.Lie NormedSpace
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData) (X : real S.space)

def line (t : ℝ) : S.H :=
  S.matrix.rep.symm ⟨exEquiv (matrices S.space) (t • X.val),
    ex_real (matrices S.space) ((real S.space).smul_mem t X.prop)⟩

theorem line_matrix (t : ℝ) :
    mat S.matrix (line X t) = exp (t • matrices S.space X.val) := by
  change matrices S.space (S.matrix.rep (line X t)).val.toLinearMap = _
  rw [line,S.matrix.rep.apply_symm_apply]
  exact (ex_map (matrices S.space) _).trans (congrArg exp (map_smul (matrices S.space) _ _))

include a in
theorem lift : ∃ d : ℝ → S.G, Direction d ∧
    ∀ t : ℝ, S.native.represent (d t) = exp (t • matrices S.space X.val) := by
  have hc : Continuous (line X) := by
    apply S.native.native.continuous_iff.mpr
    change Continuous (fun t ↦ mat S.matrix (line X t))
    simp only [line_matrix]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have h0 : line X 0 = 1 := by
    apply mat_injective S.matrix
    rw [line_matrix,map_one,zero_smul,NormedSpace.exp_zero]
  have hm (u v : ℝ) : line X (u+v) = line X u * line X v := by
    apply mat_injective S.matrix
    rw [map_mul,line_matrix,line_matrix,line_matrix,add_smul]
    exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)
  obtain ⟨d,hz,ha,hc,he⟩ := S.native.cover.lift_line a.finite _ hc h0 hm
  refine ⟨d,⟨hc,hz,ha⟩,fun t ↦ ?_⟩
  rw [ClassicalRoots.Native.Extension.represent,MonoidHom.comp_apply,he,line_matrix]

def axis : ℝ → S.G := (lift a X).choose

theorem direction : Direction (axis a X) := (lift a X).choose_spec.1

theorem matrix (t : ℝ) :
    S.native.represent (axis a X t) = exp (t • matrices S.space X.val) :=
  (lift a X).choose_spec.2 t

theorem velocity :
    HasDerivAt (S.native.represent ∘ axis a X) (matrices S.space X.val) 0 := by
  rw [show S.native.represent ∘ axis a X = _ from funext (matrix a X)]
  exact exp_derivative (S := S) _

theorem injective : Function.Injective (axis a) := by
  intro X Y h
  have hx := velocity a X
  rw [h] at hx
  exact Subtype.ext ((matrices S.space).injective (hx.unique (velocity a Y)))

include a in
theorem existsUnique_axis (d : ℝ → S.G) (h : Direction d) :
    ∃! X : real S.space, axis a X = d := by
  obtain ⟨X,hx⟩ := exponential h
  have he := unique a (direction a X).add h.add (fun t ↦ (matrix a X t).trans (hx t).symm)
  exact ⟨X,he,fun _ e ↦ injective a (e.trans he.symm)⟩

end BMSZ.Theory.GoodDirections
