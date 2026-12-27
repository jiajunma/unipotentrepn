import CombUnipotent.Analysis.SphericalUpperData
import CombUnipotent.Analysis.PrincipalEndpoint

/-!
# Quaternionic instances of the group and radial interfaces

For the rank-one principal series the A-height is obtained directly from
the normalized modular weight. Absolute value chooses the positive Cartan
representative for both signs of a radial coordinate.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Bruhat.Cell
open RootDensity Real MeasureTheory
open QuaternionicBoundary

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dg : Measure G} {db : Measure B}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

section
variable {a : Coord 1 → G} {A : Adjoint B K outside a ι m} (Z : Cell D A E dg db)

def outsideHC : HC (n := 1) (2/2) 4 1 (D.profile (R := outside) dk a outside.chamber) := by
  rw [show (4 : ℝ) = outside.kind.mult^2 by norm_num [outside,Kind.mult],
    show (1 : ℝ) = outside.kind.nu outside.dim by norm_num [outside,Kind.nu,Signature.dim]]
  exact Z.target dk

def outsideInput {C : ℝ} (hC : 0 < C) :
    Input (m := 1) 2 4 1 (-1) (D.profile (R := outside) dk a outside.chamber)
      (outside.jacobian C) (fun _ ↦ 1) := by
  refine ⟨by norm_num, Z.outsideHC dk, ?_, fun _ ↦ zero_le_one, trivial_input (Z.outsideHC dk)⟩
  rw [show (4 : ℝ) = outside.kind.beta by norm_num [outside, Kind.beta, Kind.mult],
    show (1 : ℝ) = outside.kind.nu outside.dim by norm_num [outside, Kind.nu, Signature.dim]]
  exact outside.density hC

end

section
variable {a : Coord 1 → G} {A : Adjoint B K middle a ι m} (Z : Cell D A E dg db)

def middleHC : HC (n := 1) (2/2) 4 3 (D.profile (R := middle) dk a middle.chamber) := by
  rw [show (4 : ℝ) = middle.kind.mult^2 by norm_num [middle,Kind.mult],
    show (3 : ℝ) = middle.kind.nu middle.dim by norm_num [middle,Kind.nu,Signature.dim]]
  exact Z.target dk

def middleInput {C : ℝ} (hC : 0 < C) :
    Input (m := 1) 2 4 3 (-3) (D.profile (R := middle) dk a middle.chamber)
      (middle.jacobian C) (fun _ ↦ 1) := by
  refine ⟨by norm_num, Z.middleHC dk, ?_, fun _ ↦ zero_le_one,
    trivial_bounded (by norm_num) (by norm_num) (Z.middleHC dk)⟩
  rw [show (4 : ℝ) = middle.kind.beta by norm_num [middle, Kind.beta, Kind.mult],
    show (3 : ℝ) = middle.kind.nu middle.dim by norm_num [middle, Kind.nu, Signature.dim]]
  exact middle.density hC

end

section
variable {a : Coord 2 → G} {A : Adjoint B K doubled a ι m} (Z : Cell D A E dg db)

def doubledHC : HC (n := 2) (2/2) 4 5 (D.profile (R := doubled) dk a doubled.chamber) := by
  rw [show (4 : ℝ) = doubled.kind.mult^2 by norm_num [doubled, Kind.mult],
    show (5 : ℝ) = doubled.kind.nu doubled.dim by norm_num [doubled, Kind.nu, Signature.dim]]
  exact Z.target dk

end

section
variable {a : Coord 2 → G} {A : Adjoint B K Principal.middle a ι m} (Z : Cell D A E dg db)

def principalMiddleHC : HC (n := 2) (2/2) 4 7
    (D.profile (R := Principal.middle) dk a Principal.middle.chamber) := by
  rw [show (4 : ℝ) = Principal.middle.kind.mult^2 by norm_num [Principal.middle, Kind.mult],
    show (7 : ℝ) = Principal.middle.kind.nu Principal.middle.dim by
      norm_num [Principal.middle, Kind.nu, Signature.dim]]
  exact Z.target dk

end

section
variable {a : Coord 1 → G} {A : Adjoint B K Principal.source a ι m} (Z : Cell D A E dg db)

def fold (r : Coord 1) : Coord 1 := fun i ↦ |r i|

theorem fold_mem (r : Coord 1) : fold r ∈ Principal.source.chamber :=
  ⟨fun i j hij ↦ False.elim ((ne_of_lt hij) (Subsingleton.elim (α := Fin 1) i j)),
    fun _ ↦ .inl (abs_nonneg _)⟩

theorem rho_fold (r : Coord 1) :
    rho (n := Principal.source.rank) Principal.source.kind.alpha Principal.source.kind.beta
      (Principal.source.kind.nu Principal.source.dim) (fold r) = 3 * |r 0| := by
  change rho (n := 1) _ _ _ (fold r) = _
  norm_num [rho, fold, Principal.source, Kind.alpha, Kind.nu, Kind.mult, Signature.dim,
    moment, mass]

def projection (Z : Cell D A E dg db) : Principal.Projection dk where
  height r k := log (D.weight (k * a (fold r))) / 3
  measurable r := by
    have h : Continuous (fun k : K ↦ D.weight (k*a (fold r))) :=
      by
        simp_rw [Z.seed.weight]
        exact (Z.seed.r.continuous.comp (Z.seed.cont.comp (D.cont_β.comp
          (continuous_subtypeVal.mul continuous_const)))).rexp
    exact (h.log (fun _ ↦ (D.weight_pos _).ne')).measurable.div_const 3
  inverse r k := by
    have h₁ := A.weight_lower D k (fold_mem r)
    have h₂ := A.weight_upper D k (fold_mem r)
    rw [rho_fold r, ← le_log_iff_exp_le (D.weight_pos _)] at h₁
    rw [rho_fold r, ← log_le_iff_le_exp (D.weight_pos _)] at h₂
    rw [exp_le_exp, exp_le_exp]
    constructor <;> linarith

omit [BorelSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace K]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
  [db.IsHaarMeasure] [BorelSpace B] in
theorem projection_xi (r : Coord 1) :
    (Z.projection dk).xi r = D.sphericalFunction dk (a (fold r)) := by
  unfold Principal.Projection.xi ANCoordinates.sphericalFunction
  apply integral_congr_ae
  refine ae_of_all _ fun k ↦ ?_
  dsimp only [projection]
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), exp_log (D.weight_pos _)]

omit [BorelSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace K]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
  [db.IsHaarMeasure] [BorelSpace B] in
theorem projection_measurable (ha : Continuous a) :
    Measurable (Function.uncurry (Z.projection dk).height) := by
  have hf : Continuous fold := by unfold fold; fun_prop
  have h : Continuous (fun z : Coord 1 × K ↦ D.weight (z.2 * a (fold z.1))) := by
    simp_rw [Z.seed.weight]
    exact (Z.seed.r.continuous.comp (Z.seed.cont.comp (D.cont_β.comp
      ((continuous_subtypeVal.comp continuous_snd).mul ((ha.comp hf).comp continuous_fst))))).rexp
  exact (h.log (fun _ ↦ (D.weight_pos _).ne')).measurable.div_const 3

def projectionHC : HC (2/2) 4 3 (Z.projection dk).xi := by
  let H : HC (n := 1) (2/2) 4 3
      (D.profile (R := Principal.source) dk a Principal.source.chamber) := by
    rw [show (4 : ℝ) = Principal.source.kind.mult^2 by norm_num [Principal.source, Kind.mult],
      show (3 : ℝ) = Principal.source.kind.nu Principal.source.dim by
        norm_num [Principal.source, Kind.nu, Signature.dim]]
    exact Z.target dk
  have he (r : Coord 1) : (Z.projection dk).xi r =
      D.profile (R := Principal.source) dk a Principal.source.chamber (fold r) := by
    exact (Z.projection_xi dk r).trans
      (D.profile_mem (R := Principal.source) dk a _ (fold_mem r)).symm
  refine ⟨fun r ↦ (he r).symm ▸ H.pos (fold r), H.C, H.hC, H.k, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [he]
    simpa only [poly, rho, mass, moment, fold, abs_abs] using H.upper (fold r)
  · rw [he]
    simpa only [rho, mass, moment, fold, abs_abs] using H.lower (fold r)

def projectionInput {C : ℝ} (hC : 0 < C) :
    Input 2 4 3 (-2) (Z.projection dk).xi (Principal.source.jacobian C) (Z.projection dk).phi :=
  (Z.projection dk).input hC (Z.projectionHC dk)

end
end BMSZ.Analysis.Positive.Bruhat.Cell
