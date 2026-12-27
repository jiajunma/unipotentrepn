import CombUnipotent.Analysis.PrincipalWittStrong
import CombUnipotent.Analysis.QuaternionAxesVolume

/-! # The two Schwartz-space oscillators in their respective real polarizations -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg
open QuaternionAxes (axis axis_surj pack_volume)

variable {s : Form}

def position (g : Iso s) : Coord 8 ≃L[ℝ] Coord 8 :=
  QuaternionAxes.pack.symm.trans ((act g).trans QuaternionAxes.pack)

theorem position_pack (g : Iso s) (q : Column) :
    position g (QuaternionAxes.pack q) = QuaternionAxes.pack (act g q) := by
  simp [position]

theorem position_mul (g h : Iso s) (x : Coord 8) :
    position (g*h) x = position g (position h x) := by
  obtain ⟨q,rfl⟩ := QuaternionAxes.pack.surjective x
  rw [position_pack,position_pack,position_pack,act_mul]

theorem position_one (s : Form) (x : Coord 8) : position (1 : Iso s) x = x := by
  obtain ⟨q,rfl⟩ := QuaternionAxes.pack.surjective x
  rw [position_pack,act_one]

theorem position_inv (g : Iso s) : (position g).symm = position g⁻¹ := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply (position g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,← position_mul,mul_inv_cancel,position_one]

theorem position_cont (s : Form) (x : Coord 8) :
    Continuous (fun g : Iso s ↦ position g x) := by
  obtain ⟨q,rfl⟩ := QuaternionAxes.pack.surjective x
  simp only [position_pack]
  apply QuaternionAxes.pack.continuous.comp
  have e := (act_cont s).comp (continuous_id'.prodMk (continuous_const (y := q)))
  exact e

theorem position_volume (g : Iso s) : MeasurePreserving (position g) volume volume :=
  pack_volume.comp ((act_volume g).comp
    (pack_volume.symm QuaternionAxes.pack.toHomeomorph.toMeasurableEquiv))

def op (g : Iso s) : Model 8 ≃L[ℂ] Model 8 :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (position g⁻¹))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (position g))
    (by
      ext1 u
      ext x
      change u (position g (position g⁻¹ x)) = u x
      rw [← position_mul,mul_inv_cancel,position_one])
    (by
      ext1 u
      ext x
      change u (position g⁻¹ (position g x)) = u x
      rw [← position_mul,inv_mul_cancel,position_one])

theorem op_apply (g : Iso s) (u : Model 8) (x : Coord 8) :
    op g u x = u (position g⁻¹ x) := rfl

theorem op_iso (g : Iso s) (u v : Model 8) :
    pairing (op g u) (op g v) = pairing u v :=
  (position_volume g⁻¹).integral_comp
    (position g⁻¹).toHomeomorph.measurableEmbedding (fun x ↦ u x * star (v x))

theorem phase_axis (g : Iso s) (q p x : Column) (z : ℝ) :
    phase (sym g (axis q p z)) (QuaternionAxes.pack x) =
      phase (axis q p z) (position g⁻¹ (QuaternionAxes.pack x)) := by
  rw [sym_axis,position_pack]
  simp only [phase,QuaternionAxes.axis,QuaternionAxes.pack_dot]
  change z + √2 * dot (momentum g p) x + dot (momentum g p) (act g q) =
    z + √2 * dot p (act g⁻¹ x) + dot p q
  rw [dot_momentum,dot_covariance]

theorem op_cov (g : Iso s) (a : Point 8) (u : Model 8) :
    op g (Heisenberg.rho a u) = Heisenberg.rho (sym g a) (op g u) := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  ext y
  obtain ⟨x,rfl⟩ := QuaternionAxes.pack.surjective y
  rw [op_apply,rho_apply,rho_apply,phase_axis,op_apply,map_add (position g⁻¹),map_smul (position g⁻¹),sym_axis]
  simp only [QuaternionAxes.axis,position_pack,← act_mul,inv_mul_cancel,act_one]

def lift (g : Iso s) : Implementer 8 where
  op := op g
  sym := sym g
  iso := op_iso g
  cov := op_cov g

theorem op_strong (s : Form) (u : Model 8) : Continuous (fun g : Iso s ↦ op g u) := by
  refine Pullback.strong_of_pointwise (fun g : Iso s ↦ position g⁻¹) u ?_ ?_
  · intro x
    exact (position_cont s x).comp continuous_inv
  · intro x
    simp only [position_inv,inv_inv]
    exact position_cont _ _

def osc (s : Form) : Oscillator (Iso s) 8 where
  atPoint := lift
  one u := by
    ext x
    change op (1 : Iso s) u x = _
    rw [op_apply,inv_one,position_one]
  mul g h u := by
    ext x
    change op (g*h) u x = op g (op h u) x
    rw [op_apply,op_apply,op_apply,mul_inv_rev,position_mul]
  strong := op_strong s

end BMSZ.Analysis.Principal.Model.QMat
