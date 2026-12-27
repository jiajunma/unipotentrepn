import CombUnipotent.Analysis.SphericalRootsChart
import CombUnipotent.Analysis.CartanJacobian

/-! # Ordered positive roots and the Iwasawa seed for the six signatures -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Finset Filter Topology

variable {R : Signature} {n z : ℕ}

/-- An ordering of the positive real root coordinates, with multiplicity. -/
abbrev Order (R : Signature) (n : ℕ) := Fin n ≃ R.Positive

variable (o : Order R n)

/-- The linear half-sum before taking the absolute values in the radial formula. -/
def half (R : Signature) : Coord R.rank →L[ℝ] ℝ :=
  ((2:ℝ)⁻¹ • ∑ a : R.Positive, R.rootLin a).toContinuousLinearMap

def w (t : Coord R.rank) : Coord n := fun i ↦ R.rootVal t (o i)

theorem ordered (t : Coord R.rank) (f : ℝ → ℝ) :
    (∏ i, f (w o t i)) = R.rootProd f t :=
  (o.prod_comp (fun a ↦ f (R.rootVal t a))).trans (R.prod_rootVal _ _)

theorem sum (t : Coord R.rank) : ∑ i, w o t i = 2 * half R t := by
  have h : 2 * half R t = ∑ a : R.Positive, R.rootVal t a := by
    simp only [half,LinearMap.coe_toContinuousLinearMap',LinearMap.smul_apply,
      LinearMap.sum_apply,R.rootLin_apply,smul_eq_mul]
    ring
  rw [h]
  exact o.sum_comp (R.rootVal t)

theorem half_eq (R : Signature) (t : Coord R.rank) : 2 * half R t = R.rootSum t := by
  let e : Order R (Fintype.card R.Positive) := (Fintype.equivFin _).symm
  apply exp_injective
  rw [← sum e,exp_sum,ordered,R.exp_product]

theorem half_formula (R : Signature) (t : Coord R.rank) :
    half R t = ∑ i : Fin R.rank, (R.kind.mult * R.kind.nu R.dim / 2 -
      R.kind.beta * i.val) * t i := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [half_eq,Signature.rootSum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [R.row]; ring)

theorem half_chamber (R : Signature) {t : Coord R.rank} (ht : t ∈ R.chamber) :
    half R t = rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t :=
  mul_left_cancel₀ (two_ne_zero (α := ℝ)) ((half_eq R t).trans (R.sum_eq t ht))

abbrev Index (n z : ℕ) := Fin n ⊕ Fin n ⊕ Fin z

def ambient (z : ℕ) (t : Coord R.rank) : Index n z → ℝ
  | .inl i => w o t i
  | .inr (.inl i) => -w o t i
  | .inr (.inr _) => 0

theorem table (z : ℕ) : AdjointTable R (ambient o z) := by
  intro t f hf
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [ambient,hf,prod_const_one,mul_one,← prod_mul_distrib]
  exact ordered o t (fun x ↦ f x * f (-x))

/-- Euclidean dual of the half-sum. In split type D the final component
vanishes, including the one-dimensional torus in rank one. -/
def height (R : Signature) : Coord R.rank :=
  fun i ↦ R.kind.mult * R.kind.nu R.dim / 2 - R.kind.beta * i.val

theorem height_eq (R : Signature) (i : Fin R.rank) :
    height R i = R.kind.beta * (R.rank - 1 - (i.val : ℝ)) + R.short/2 + R.long := by
  rw [height,← R.offset,R.pair_eq]
  ring

theorem height_bound (R : Signature) (i : Fin R.rank) :
    R.short/2 + (R.long : ℝ) ≤ height R i := by
  have he : (i.val : ℝ) + 1 ≤ R.rank := by exact_mod_cast i.isLt
  rw [height_eq]
  linarith [mul_nonneg R.kind.beta_pos.le (show 0 ≤ R.rank-1-(i.val:ℝ) by linarith)]

theorem height_decreasing (R : Signature) {i j : Fin R.rank} (h : i < j) :
    height R j < height R i := by
  have he : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp h
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left he R.kind.beta_pos) _

theorem positive_root (R : Signature) (i : R.Positive) : 0 < R.rootVal (height R) i := by
  rcases i with ⟨a, (⟨b, (_|_), k⟩ | k | k)⟩
  · exact sub_pos.mpr (height_decreasing R (mem_Ioi.mp b.property))
  · have hh : 0 ≤ height R b := le_trans (by positivity) (height_bound R b)
    exact add_pos_of_pos_of_nonneg (hh.trans_lt (height_decreasing R (mem_Ioi.mp b.property))) hh
  · have hs : 0 < R.short := Fin.pos k
    exact lt_of_lt_of_le (by positivity) (height_bound R a)
  · have hs : 0 < R.long := Fin.pos k
    exact mul_pos two_pos (lt_of_lt_of_le (by positivity) (height_bound R a))

theorem w_pos (i : Fin n) : 0 < w o (height R) i := positive_root R _

theorem w_smul (c : ℝ) (t : Coord R.rank) (i : Fin n) :
    w o (c • t) i = c * w o t i := (R.rootLin (o i)).map_smul c t

theorem shrink (x : Coord n) :
    Tendsto (fun s : ℝ ↦ dilate (w o (s • height R)) x) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.atTop_mul_const (w_pos o i) tendsto_id)
  simpa only [Function.comp_def,id,dilate,w_smul,zero_mul,Pi.zero_apply] using he.mul_const (x i)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    {B K : Subgroup G} [LocallyCompactSpace B] (D : ANCoordinates B K)
    (C : Triangular.Chart B (w o))

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    [LocallyCompactSpace B] in
theorem contract (b : B) : Tendsto
    (fun s : ℝ ↦ (C.axis (s • height R))⁻¹ * b * C.axis (s • height R))
    atTop (𝓝 (C.axis (C.H b))) := by
  simp only [C.diagonal]
  exact (C.split.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (shrink o _))

theorem modulus (b : B) : (modularCharacter b : ℝ) = exp (2 * half R (C.H b)) := by
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hc := ANCoordinates.modular_continuous C.db
  have h := (hc.tendsto _).comp (contract o C b)
  have he (x : B) : modularCharacter (x⁻¹ * b * x) = modularCharacter b := by
    rw [map_mul,map_mul,mul_comm (modularCharacter x⁻¹),mul_assoc,← map_mul,inv_mul_cancel,
      map_one,mul_one]
  simp only [Function.comp_def,he] at h
  have hv := tendsto_nhds_unique tendsto_const_nhds h
  rw [C.modular_axis,sum] at hv
  exact hv

def seed : Bruhat.Seed D (Coord R.rank) where
  H := C.H
  cont := C.H_cont
  product := C.H_mul
  r := half R
  modulus := modulus o C

end BMSZ.Analysis.Positive.ClassicalRoots
