import CombUnipotent.Analysis.PrincipalWittEndpoint

/-!
# Reversing the tensor product

The source factor in this realization is itself the oscillator restricted
to the first matrix group. Both copies use their actual Schwartz spaces.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real MeasureTheory Heisenberg QuaternionicBoundary

def swap (W : Oscillator (Sp × Ostar) 8) : Oscillator (Ostar × Sp) 8 where
  atPoint a := W.atPoint a.swap
  one := W.one
  mul x y := W.mul x.swap y.swap
  strong u := (W.strong u).comp continuous_swap

abbrev source (W : Oscillator (Sp × Ostar) 8) (g : Sp) := W.coeff (g,1)

theorem weight_exchange (x y : Coord 1) : weightSum 2 4 4 x y = weightSum 2 4 4 y x := by
  simp [weightSum,add_comm,abs_sub_comm]
  ring

variable {J : Type*} [TopologicalSpace J] {W : Oscillator (Sp × Ostar) 8}
  (D : Frames (J := J) W)

def swapChart (D : Frames (J := J) W) : OscillatorChart J 8 (swap W).coeff 2 4 4
    (orthCoord.coord ∘ Prod.fst) (spCoord.coord ∘ Prod.snd) where
  op := D.chart.op
  cont := D.chart.cont
  u := D.chart.u
  v := D.chart.v
  model a x y := by
    obtain ⟨w,z,k,j,hw,hz,h⟩ := D.chart.model a.swap x y
    refine ⟨w,z,k,j,?_,hz,h⟩
    rw [weight_exchange]
    convert hw using 1
    rfl

def decay (t : Coord 1) := exp (-(2/2) * 4 * mass t)

def decay_input : Input 2 (2^2) 3 1 (sp.xi (dk .symplectic))
    (QuaternionicBoundary.middle.jacobian (sp.scale (dk .symplectic) ds)) decay := by
  have he : (2:ℝ)^2 = 4 := by norm_num
  rw [he]
  refine ⟨by norm_num,spHC,middle_density (sp.scale_pos _ _),fun _ ↦ (exp_pos _).le,
    (isBounded_iff (by norm_num : (0:ℝ) ≤ 2) spHC).mpr ⟨1,0,one_pos,fun x ↦ ?_⟩⟩
  simp [decay,poly,growth,BMSZ.Analysis.rho,moment]
  linarith

theorem source_meas (W : Oscillator (Sp × Ostar) 8) (u v : Model 8) :
    Measurable (fun g ↦ source W g u v) :=
  ((W.coeff_continuous u v).comp (continuous_id.prodMk continuous_const)).measurable

variable [CompactSpace J]

include D in
theorem source_control :
    Nonempty (Controlled (source W) (decay ∘ spCoord.coord)) := by
  let S := swapChart D
  obtain ⟨p,q,hp,hq,h⟩ := oscillator_coeffBound S.op S.cont S.u S.v
  refine ⟨⟨p,q,hp,hq,fun _ ↦ (exp_pos _).le,?_,source_meas _⟩⟩
  intro g u v
  have he : joint (2/2) (2^2) 4 4 (0 : Coord 1) (spCoord.coord g) =
      -(2/2) * 4 * mass (spCoord.coord g) := by
    simp [joint,mass,mixed,abs_nonneg]
  have hb := h _ _ _ S.model (1,g) u v
  simp only [Function.comp_apply,orth_zero,he] at hb
  exact hb

abbrev Tensor := CompletedTensor (Model 8) (Model 8)

abbrev moveRight (W : Oscillator (Sp × Ostar) 8) (h : Ostar) :=
  CompletedTensor.map (ContinuousLinearMap.id ℂ (Model 8)) ((swap W).move.left h)

include D in
theorem reverse_bound :
    ∃ (p q : Seminorm ℂ Tensor) (c : ℝ) (I : MatrixIntegral ds (source W) (source W) p q c),
      0 < c ∧ Nonempty (ReducedBound I.form (moveRight W)
        orthCoord.coord 2 1 (orth.xi (dk .orthogonal))) := by
  obtain ⟨P⟩ := source_control D
  obtain ⟨p,q,c,I,hc,hI⟩ := OscillatorChart.first_lift
    (N := 4) (N' := 4) (t := orthCoord.coord) (B := (swap W).coeff)
    decay_input (ν := 1) (Ξ := orth.xi (dk .orthogonal))
    (by rw [show (2:ℝ)^2 = 4 by norm_num]; exact orthHC)
    spCoord (by unfold decay mass; fun_prop) (by norm_num) P (swap W).move
    (swapChart D) orth_zero (source_meas W)
  rw [show (4:ℝ)-1-loss (2*2) (1+4-3) = 1 by norm_num [loss]] at hI
  exact ⟨p,q,c,I,hc,hI⟩

end BMSZ.Analysis.Principal.Model.QMat
