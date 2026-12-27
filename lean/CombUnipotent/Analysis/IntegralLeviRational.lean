import CombUnipotent.Analysis.IntegralLeviFraction

/-! # Matrix arithmetic for rational arcs -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


variable {p q : ℂ → Module.End ℂ V}

def RationalEnd (Ω : Set ℂ) (p : ℂ → Module.End ℂ V) :=
  ∀ x : V, ∀ φ : Module.Dual ℂ V, FracOn Ω fun z ↦ φ (p z x)

theorem expand (P : Module.End ℂ V) :
    P = ∑ j, ((Module.finBasis ℂ V).coord j).smulRight (P (Module.finBasis ℂ V j)) := by
  let e := Module.finBasis ℂ V
  ext v
  simpa only [LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,
    map_sum,map_smul] using (congrArg P (e.sum_repr v)).symm

namespace RationalEnd

omit [FiniteDimensional ℂ V] in
theorem const (Ω : Set ℂ) (P : Module.End ℂ V) : RationalEnd Ω (fun _ ↦ P) :=
  fun _ _ ↦ FracOn.const _ _

omit [FiniteDimensional ℂ V] in
theorem affine (Ω : Set ℂ) (P Q : Module.End ℂ V) : RationalEnd Ω (fun z ↦ P + z • Q) := by
  intro x φ
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  exact (FracOn.const _ _).add ((FracOn.var _).mul (FracOn.const _ _))

theorem coord (h : RationalEnd Ω p) (φ : Coordinate V) : FracOn Ω (fun z ↦ φ (p z)) := by
  let e := Module.finBasis ℂ V
  let F (i) : Module.Dual ℂ V := φ ∘ₗ LinearMap.smulRightₗ (e.coord i)
  have hh (z) : φ (p z) = ∑ j, F j (p z (e j)) := by
    conv => lhs;rw [expand (p z),map_sum]
    rfl
  simp_rw [hh]
  exact FracOn.sum _ (fun i ↦ h _ (F i))

theorem eval (h : RationalEnd Ω p) (P : Poly V) : FracOn Ω (fun z ↦ ev (p z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ev];exact FracOn.const _ _
  | add p q ih ih' => simp only [map_add]; exact ih.add ih'
  | mul_X p i ih => simp only [map_mul,ev,MvPolynomial.eval_X]; exact ih.mul (h.coord i)

theorem mul (h : RationalEnd Ω p) (k : RationalEnd Ω q) :
    RationalEnd Ω (fun z ↦ p z * q z) := by
  let e := Module.finBasis ℂ V
  intro x φ
  have hh (z) : φ ((p z * q z) x) =
      ∑ i, e.coord i (q z x) * φ (p z (e i)) := by
    simpa only [Module.Basis.coord_apply,map_sum,map_smul,smul_eq_mul,mul_apply_eq_comp]
      using (congrArg (fun v ↦ φ (p z v)) (e.sum_repr (q z x))).symm
  simp_rw [hh]
  exact FracOn.sum _ (fun i ↦ (k x (e.coord i)).mul (h (e i) φ))

theorem det (h : RationalEnd Ω p) : FracOn Ω (fun z ↦ LinearMap.det (p z)) := by
  let e := Module.finBasis ℂ V
  simp_rw [← LinearMap.det_toMatrix e,Matrix.det_apply']
  refine FracOn.sum _ (fun σ ↦ ?_)
  simp only [LinearMap.toMatrix_apply]
  exact (FracOn.const _ _).mul (FracOn.prod _ (fun i ↦ h (e i) (e.coord (σ i))))

theorem inverse (h : RationalEnd Ω p) (hu : ∀ z ∈ Ω, LinearMap.det (p z) ≠ 0)
    (hv : ∀ z ∈ Ω, p z * q z = 1) : RationalEnd Ω q := by
  intro v φ
  have h₁ : RationalEnd Ω (fun z ↦ p z + φ.smulRight v) := by
    intro x ψ
    simp only [LinearMap.add_apply,map_add]
    exact (h x ψ).add (FracOn.const _ _)
  refine (((h₁.det.div h.det hu).sub (FracOn.const _ 1))).congr fun z hz ↦ ?_
  have hu' : p z (q z v) = v := DFunLike.congr_fun (hv z hz) v
  have he : p z + φ.smulRight v = p z ∘ₗ (1 + φ.smulRight (q z v)) := by
    apply LinearMap.ext
    intro x
    change p z x + φ x • v = p z (x + φ x • q z v)
    rw [map_add,map_smul,hu']
  rw [he,LinearMap.det_comp,update_det,mul_div_cancel_left₀ _ (hu z hz),add_sub_cancel_left]

end RationalEnd

end BMSZ.Analysis.SectionTen.Moment.Cycle
