import CombUnipotent.Analysis.IntegralFockPal
import CombUnipotent.Analysis.CartanLieFormula

/-! # The inverse difference is a local coordinate on the symmetric slice -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

def definingOp : G →* Module.End ℂ V := (op M).comp D.cover.proj

def Anti (g : G) := C.theta (D.definingOp g) = D.definingOp g⁻¹

theorem axis_anti (i) (t : ℝ) : D.Anti ((D.paths hf).line i t) := by
  let A := (D.axes hf).axis i
  unfold Anti
  rw [← A.inverse]
  ext x
  obtain ⟨y,rfl⟩ : ∃ y, C.L y = x :=
    ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩
  rw [C.theta_L]
  have h := A.reverse (-t) y
  rw [neg_neg] at h
  exact h.symm

theorem word_theta (l) (u : Room C) :
    C.theta (D.definingOp (D.pathWord hf l u)) = D.definingOp (D.pathWord hf l (-u)) := by
  induction l with
  | nil =>
    change C.theta (D.definingOp 1) = D.definingOp 1
    rw [map_one]; exact (theta_eq _).mpr fun _ ↦ rfl
  | cons i l ih =>
    have he := D.axis_anti hf i (u i)
    unfold Anti at he
    rw [← ((D.axes hf).axis i).inverse] at he
    change C.theta (D.definingOp ((D.paths hf).line i (u i) * D.pathWord hf l u)) =
      D.definingOp ((D.paths hf).line i (-u i) * D.pathWord hf l (-u))
    rw [map_mul D.definingOp,map_mul D.definingOp,C.theta_mul,he,ih]

theorem pal_anti (u) : D.Anti (D.pal hf u) := by
  rw [Anti,D.pal_inv]
  exact D.word_theta hf _ _

omit [IsTopologicalGroup G] [T2Space G] in
theorem compact_theta (k : D.K) : C.theta (D.definingOp k) = D.definingOp k :=
  (theta_eq _).mpr ((M.mem_compact _).mp k.property).2

omit [IsTopologicalGroup G] [T2Space G] in
theorem anti_conj (k : D.K) {g} (h : D.Anti g) :
    D.Anti ((k:G) * g * (k:G)⁻¹) := by
  unfold Anti at *
  have he : C.theta (D.definingOp (k:G)⁻¹) = D.definingOp (k:G)⁻¹ := D.compact_theta k⁻¹
  simp only [mul_inv_rev,inv_inv,map_mul,C.theta_mul,D.compact_theta k,h,he,mul_assoc]

def differenceCoord (g : G) : Room C :=
  (1/4 : ℝ) • readMatrix C (D.represent g - D.represent g⁻¹)

omit [IsTopologicalGroup G] [T2Space G] in
private theorem anti_mem {g} (he : D.Anti g) :
    D.definingOp g - D.definingOp g⁻¹ ∈ noncompact C := by
  refine ⟨?_,?_⟩
  · simp only [definingOp,MonoidHom.comp_apply,map_inv]
    exact difference M _
  · unfold Anti at he
    have ht := C.theta_sq (D.definingOp g)
    rw [he] at ht
    rw [map_sub,he,ht,neg_sub]

include hf in
theorem difference_inj [IsTopologicalGroup H] :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U, ∀ h ∈ U, D.Anti g → D.Anti h →
      D.differenceCoord g = D.differenceCoord h → g = h := by
  let T := (D.matched.basis D.matched.seed).frame M D.native
  obtain ⟨U,hU,h₁,hi⟩ := T.chart_inj
  obtain ⟨W,hw,hW,hj⟩ := D.cover.neighborhood hf 1
  refine ⟨W ∩ D.cover.proj ⁻¹' U,hW.inter (hU.preimage D.cover.cont),
    ⟨hw,by simp [h₁]⟩,fun g hg h hh e f ha ↦ ?_⟩
  apply hj hg.1 hh.1
  apply hi hg.2 hh.2
  have hm : D.definingOp g - D.definingOp g⁻¹ = D.definingOp h - D.definingOp h⁻¹ := by
    apply readMatrix_inj (D.anti_mem e) (D.anti_mem f)
    rw [map_sub (matrices C),map_sub (matrices C)]
    unfold differenceCoord at ha
    rw [smul_right_inj (by norm_num : (1/4:ℝ) ≠ 0)] at ha
    exact ha
  apply congrArg T.read
  simp only [definingOp,MonoidHom.comp_apply,map_inv] at hm
  have hv := congrArg (matrices C) hm
  rw [map_sub,map_sub] at hv
  exact hv

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
