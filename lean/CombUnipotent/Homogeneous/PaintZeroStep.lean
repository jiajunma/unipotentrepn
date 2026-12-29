import CombUnipotent.Homogeneous.PaintOrigin

/-! # The lift at the singleton dual partition of type C -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

theorem zero_shape_input (h : OrbitInput (x :: xs) τ.γ)
    (ht : (τ,w) ∈ extended (x :: xs) τ.γ) (he : τ.depth = 0) :
    τ.γ = .C ∧ x = 1 ∧ xs = [] := by
  have hd := (depth_iff h ht).mp he
  have hx := h.head_pos
  have hg : τ.γ = .C := by
    cases hj : τ.γ <;> rw [hj] at hd <;> simp [orbitDim,oddDimension] at hd ⊢ <;> omega
  rw [hg] at hd
  simp [orbitDim,oddDimension] at hd
  refine ⟨hg,by omega,?_⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hy := h.tail.head_pos
    rw [List.sum_cons] at hd
    omega

theorem zero_C_lift (b : Bool) :
    liftMap .C (0,0) (Analysis.SectionTen.source (MYD.generator []) b) = MYD.generator [] := by
  have ht : Analysis.SectionTen.source (MYD.generator []) b = MYD.generator [] := by
    rw [Analysis.SectionTen.source]
    split
    · rw [twist_generator]
      rfl
    rfl
  rw [ht,liftMap,linearTheta,MYD.generator]
  simp only [Nat.cast_zero]
  rw [linear_single
    (op := fun E ↦ E.thetaLift .C 0 0) (fun E ↦ E.thetaLift_pad .C 0 0),one_smul]
  have he : ILS.thetaLift [] .C 0 0 = [[(0,0)]] := by decide
  simp [basisImage,he,ACResult.realize,show ILS.marked [(0,0)] = ILS.marked []
    from marked_pad []]

theorem empty_ordinary_step (h : OrbitInput (x :: xs) τ.γ)
    (ht : (τ,w) ∈ extended (x :: xs) τ.γ) (he : τ.depth = 0) :
    (τ.cycle w).realize =
      outputMap (Ordinary.post τ.γ τ.epsilon) (liftMap (ordinary τ.γ) τ.signature
        (Analysis.SectionTen.source (τ.descended.cycle (w.descend τ.γ)).realize
          (Ordinary.pre τ.γ w))) := by
  have hg := (zero_shape_input h ht he).1
  have hd := τ.isDescent_descended
  have hc : τ.descended.γ = .D := by rw [hd.label]; simp [PBP.nextType,hg,PBP.descentType]
  have hs := PBP.empty_signature he
  rw [hg] at hs
  simp [PBP.tag] at hs
  have hz : τ.signature = (0,0) := Prod.ext hs.1 hs.2
  rw [τ.cycle_empty _ he,τ.descended.cycle_empty _ (hd.empty he),hg,hc,hz]
  have hv : ACResult.realize [(1,[])] = MYD.generator [] := by simp [ACResult.realize,MYD.generator]
  change ACResult.realize [(1,[])] =
    liftMap .C (0,0) (Analysis.SectionTen.source (ACResult.realize [(1,[])]) _)
  rw [hv,zero_C_lift]

end BMSZ.Homogeneous
