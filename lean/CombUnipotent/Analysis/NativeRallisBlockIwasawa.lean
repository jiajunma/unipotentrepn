import CombUnipotent.Analysis.NativeRallisBlockAlign
import CombUnipotent.Analysis.NativeRallisBlockView

/-! # Actual exponents and the transported Iwasawa integral -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

open BMSZ.Analysis.Polar.Lie OpenCell.Compact.Wallach
open NativePlane (rep X₀ degree power minimal axial project_axial)

open NativePlane (density hcoord continuous_density continuous_hcoord scale scale_pos)

variable {ψ : p.large →* ℂ}
  {χ : ℝ}
  (hpow : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
    p.diagonal p.paper ψ χ)
  (hψ : Continuous ψ) (hn : 0 < R.sig.dim)

include hpow hn in
theorem induced_power (t : p.large) :
    ‖p.char ψ t‖ =
    ‖LinearMap.det (p.paper.complexBlock (p.forms.block p.space
      (p.splitCoordinates.middle p.space p.form) p.diagonal t))‖ ^
        (power R.sig + χ) := by
  have h := hpow.induced p.forms p.space _ p.diagonal t
  rw [p.paper.det_power,add_div,← p.exponent hn]
  change _ = |(restriction p.diagonal t).det| ^ _
  rw [restriction_det]
  exact h

namespace Aligned
variable {p} (r : p.Aligned)
include hpow hn in
theorem value {g : R.G} {b : R.native.model.triangular}
    (hg : R.native.cover.proj g = b) :
    ‖p.char ψ ⟨_,r.conjugate hg⟩‖ =
    Real.exp (degree R.sig χ * ∑ i, (minimal R).H b i) := by
  rw [p.induced_power hpow hn,r.det_conjugate hg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),← Real.exp_mul]
  unfold NativePlane.degree NativePlane.minimal
  congr 1
  ring

end Aligned

namespace Aligned
variable {p} (r : p.Aligned)

include hpow hψ hn in
theorem norm (g : R.G) :
    p.weight ψ ((r.u:R.G)⁻¹*g) = density R χ (R.native.cover.proj g) := by
  let D₀ := R.native.model.iwasawa
  let x := R.native.cover.proj g
  obtain ⟨v,hv⟩ := R.native.cover.onto (D₀.κ x)
  let a := g * v⁻¹
  have ha : R.native.cover.proj a = D₀.β x := by
    rw [show a = g * v⁻¹ from rfl,map_mul,map_inv,hv]
    exact (eq_mul_inv_iff_mul_eq.mpr (D₀.reconstruct x)).symm
  let w : R.native.K := ⟨v,show R.native.cover.proj v ∈ R.matrix.compact from
    hv.symm ▸ (D₀.κ x).prop⟩
  let t : p.large := ⟨_,r.conjugate ha⟩
  have e : (r.u:R.G)⁻¹*g = (t:R.G) * ↑(r.u⁻¹*w) := by
    simp [t,a,w,mul_assoc]
  rw [e,p.weight_pk hψ]
  exact r.value hpow hn ha

end Aligned

namespace Aligned
variable {p} (r : p.Aligned)

include hpow hψ hn r in
theorem average (t : Coord R.sig.rank) :
    letI := R.native.model.compact
    (∫ u : R.native.K, p.weight ψ (u * axial R t) ∂R.dk) =
      R.dk.real Set.univ * ∫ v : R.matrix.compact,
        density R χ ((v:R.H)*R.native.model.torus t) ∂probability R.matrix.compact := by
  let := R.native.model.compact
  let := R.native.model.count
  let f (v : R.matrix.compact) :=
    density R χ ((v:R.H)*R.native.model.torus t)
  have hf : Continuous f := (continuous_density _ _).comp
    (continuous_subtypeVal.mul continuous_const)
  let φ := R.native.cover.proj.subgroupComap R.matrix.compact
  have hφ : Continuous φ := (R.native.cover.cont.comp continuous_subtypeVal).subtype_mk _
  have h : (∫ v, f v ∂probability R.matrix.compact) =
      ∫ u, f (φ u) ∂probability R.native.K := by
    rw [← R.native.cover.probability_map R.matrix.compact]
    exact integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable
  rw [← integral_mul_left_eq_self (μ := R.dk)
      (fun u : R.native.K ↦ p.weight ψ (u * axial R t)) r.u⁻¹]
  conv_lhs => rw [scale R,integral_smul_measure,smul_eq_mul]
  change _ = (R.dk Set.univ).toReal * ∫ v, f v ∂probability R.matrix.compact
  rw [h]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,r.norm hpow hψ hn,map_mul,project_axial]
  rfl

end Aligned

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
