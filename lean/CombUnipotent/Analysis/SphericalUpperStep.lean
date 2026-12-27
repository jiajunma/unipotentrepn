import CombUnipotent.Analysis.SphericalUpperShell
import CombUnipotent.Analysis.HeisenbergUnitary

/-!
# One simple reflection in the open-cell integral

The structural inputs describe the rank-one A-coordinate, the splitting
of a moved root group and the translation in its Lebesgue coordinates.
The scaling factor is computed from the two ordinary block dilations.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open Real MeasureTheory
open scoped ENNReal

namespace Shell
variable {m n : ℕ}

def shrink (t : ℝ) : Space m n → Space m n :=
  Prod.map (dilate (fun _ ↦ t)) (dilate (fun _ ↦ 2*t))

theorem shrink_cont (t : ℝ) : Continuous (shrink (m := m) (n := n) t) := by
  unfold shrink dilate
  fun_prop

theorem shrink_volume (t : ℝ) :
    (volume : Measure (Space m n)).map (shrink t) =
      ENNReal.ofReal (exp (dim m n * t)) • volume := by
  let u : Coord m := fun _ ↦ t
  let v : Coord n := fun _ ↦ 2*t
  have hu : Measurable (dilate u) := by unfold dilate; fun_prop
  have hv : Measurable (dilate v) := by unfold dilate; fun_prop
  change (volume.prod volume).map (Prod.map (dilate u) (dilate v)) = _
  rw [← Measure.map_prod_map _ _ hu hv, Heisenberg.dilate_volume, Heisenberg.dilate_volume,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2
  simp only [u, v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dim]
  ring_nf

end Shell

namespace Bruhat
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The logarithmic A-coordinate of B and the half-sum on its vector space. -/
structure Seed (D : ANCoordinates B K) (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] where
  H : B → E
  cont : Continuous H
  product : ∀ b c, H (b*c) = H b + H c
  r : E →L[ℝ] ℝ
  modulus : ∀ b, (Measure.modularCharacter b : ℝ) = exp (2*r (H b))

variable (S : Seed D E)

def Seed.sectionValue (ξ : E →L[ℝ] ℝ) (ε : ℝ) (x : G) :=
  exp (S.r (S.H (D.β x)) + ε * ξ (S.H (D.β x)))

theorem Seed.section_cont (ξ : E →L[ℝ] ℝ) (ε : ℝ) :
    Continuous (S.sectionValue ξ ε) := by
  have h := S.cont.comp D.cont_β
  exact ((S.r.continuous.comp h).add (continuous_const.mul (ξ.continuous.comp h))).rexp

theorem Seed.weight (x : G) : D.weight x = exp (S.r (S.H (D.β x))) := by
  apply (sq_eq_sq₀ (D.weight_pos _).le (exp_pos _).le).mp
  rw [D.weight_sq, S.modulus, sq, ← exp_add, two_mul]

theorem Seed.on_K (ξ : E →L[ℝ] ℝ) (ε : ℝ) (k : K) :
    S.sectionValue ξ ε k = 1 := by
  have hk : D.β k = 1 := by simpa using D.read_β 1 k
  have h₁ : S.H 1 = 0 := by
    have h := S.product 1 1
    rw [one_mul] at h
    exact (add_left_cancel (show S.H 1 + S.H 1 = S.H 1 + 0 by rw [← h, add_zero]))
  simp only [Seed.sectionValue, hk, h₁, map_zero, mul_zero, add_zero, exp_zero]

/-- Coordinates of a single simple root, including its two multiplicities.
The map shift is right translation in the root group, in Lebesgue coordinates.
The coroot v is normalized by α(v) = 2. -/
structure Root (S : Seed D E) where
  m : ℕ
  n : ℕ
  v : E
  α : E →L[ℝ] ℝ
  coroot : α v = 2
  half : S.r v = Shell.dim m n
  w : K
  u : Shell.Space m n → B
  cont : Continuous u
  height : ∀ z, S.H (D.β ((w : G) * u z)) = -Shell.height z • v
  shift : B → Shell.Space m n → Shell.Space m n
  preserves : ∀ b, MeasurePreserving (shift b) volume volume
  move : ∀ (b : B) z, ∃ c : B,
    (w : G) * u z * b =
      c * ((w : G) * u (shift b (Shell.shrink (α (S.H b)) z))) ∧
      S.H c = S.H b - α (S.H b) • v

namespace Root
variable {S} (P : Root S)

def transform (ξ : E →L[ℝ] ℝ) : E →L[ℝ] ℝ := ξ - (ξ P.v) • P.α

def factor (z : Shell.Space P.m P.n) := (P.w : G) * P.u z

theorem factor_cont : Continuous P.factor :=
  continuous_const.mul (continuous_subtypeVal.comp P.cont)

def change (b : B) := P.shift b ∘ Shell.shrink (P.α (S.H b))

theorem change_meas (b : B) : Measurable (P.change b) :=
  (P.preserves b).measurable.comp (Shell.shrink_cont _).measurable

theorem jac (b : B) :
    (volume : Measure (Shell.Space P.m P.n)).map (P.change b) =
      ENNReal.ofReal (exp (Shell.dim P.m P.n * P.α (S.H b))) • volume := by
  rw [change, ← Measure.map_map (P.preserves b).measurable (Shell.shrink_cont _).measurable,
    Shell.shrink_volume, Measure.map_smul, (P.preserves b).map_eq]
  exact (P.preserves b).measurable.aemeasurable

theorem chart (ξ : E →L[ℝ] ℝ) (ε : ℝ) (z : Shell.Space P.m P.n) :
    S.sectionValue ξ ε (P.factor z) = Shell.kernel (ξ P.v * ε) z := by
  rw [Seed.sectionValue, factor, P.height, map_smul, map_smul, P.half,
    smul_eq_mul, smul_eq_mul, Shell.kernel]
  ring_nf

theorem pointwise (ξ : E →L[ℝ] ℝ) (ε : ℝ) (x : G) (z : Shell.Space P.m P.n) :
    S.sectionValue ξ ε (P.factor z * x) =
      Shell.kernel (ξ P.v * ε) (P.change (D.β x) z) *
      exp (-(Shell.dim P.m P.n * P.α (S.H (D.β x)))) *
      S.sectionValue (P.transform ξ) ε x := by
  obtain ⟨c, hc, hH⟩ := P.move (D.β x) z
  have he : D.β (P.factor z * x) = c * D.β (P.factor (P.change (D.β x) z)) := by
    have hk (y : G) : D.β (y * D.κ x) = D.β y := by
      rw [D.β_mul, ← Subgroup.coe_mul, show D.β (↑(D.κ y * D.κ x) : G) = 1 by
        simpa using D.read_β 1 (D.κ y * D.κ x), mul_one]
    rw [← D.left_β, ← hk (c * P.factor (P.change (D.β x) z))]
    rw [show (c : G) * P.factor (P.change (D.β x) z) = P.factor z * D.β x from hc.symm,
      mul_assoc, D.reconstruct]
  rw [← P.chart ξ ε, Seed.sectionValue, he, S.product, hH, map_add, map_add, map_sub, map_sub,
    map_smul, map_smul, P.half, smul_eq_mul, smul_eq_mul, Seed.sectionValue, Seed.sectionValue,
    transform, sub_apply, smul_apply, smul_eq_mul,
    ← exp_add, ← exp_add]
  ring_nf

end Root
end Bruhat
end BMSZ.Analysis.Positive
