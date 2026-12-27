import CombUnipotent.Analysis.SharpNative
import CombUnipotent.Analysis.SharpModel

/-! # Exact conditions for the joint model on the classical groups -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {S T : Signature} {μ W : ℝ}
open ActualMargins
variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh]
  {t : G → Coord S.rank} {r : H → Coord T.rank}
  (L : Symplectic.Formula S t dg) (M : Symplectic.Formula T r dh)
  (ht : Measurable t) (hr : Measurable r)

include ht hr in
theorem haar_profile (hs : L.region = ordered S) (ht' : M.region = ordered T)
    (h : T.kind = S.kind.dual) (μ W : ℝ) (k l : ℕ) :
    Integrable (profile S T μ W k l ∘ polar S T t r) (dg.prod dh) ↔
    Margins S T S.kind.alpha S.kind.beta (first S T μ) (last S T W) := by
  have eq : (fun z ↦ profile S T μ W k l z * T.restricted M.region M.b z.2 *
      S.restricted L.region L.b z.1) = fun z ↦ (L.b*M.b) *
      weighted S T S.kind.alpha S.kind.beta (first S T μ) (last S T W) k l z := by
    funext z
    rw [ht',hs,profile,weighted,mul_assoc (poly _ _ * _),mul_assoc (poly _ _ * _),
      model_density h]
    ring
  rw [integrable_product_iff L M ht hr _ (profile_measurable _ _ _ _ _ _) (profile_nonneg _ _ _ _ _ _),
    eq, integrable_const_mul_iff (mul_pos L.pos M.pos).ne'.isUnit _]
  exact weighted_iff _ _ S.kind.alpha_pos S.kind.beta_pos.le _ _ _ _

open SectionTen.InductionStep
variable (B A : ClassicalGroup)

abbrev coords := polar B.sig A.sig B.native.coord A.native.coord

theorem coords_measurable : Measurable (coords B A) :=
  polar_measurable B.continuous.measurable A.continuous.measurable

theorem classical_profile (h : A.sig.kind = B.sig.kind.dual) (μ W : ℝ) (k l : ℕ) :
    Integrable (profile B.sig A.sig μ W k l ∘ coords B A) (B.dg.prod A.dg) ↔
    Margins B.sig A.sig B.sig.kind.alpha B.sig.kind.beta
      (first B.sig A.sig μ) (last B.sig A.sig W) := by
  have := B.σfinite
  have := A.σfinite
  exact haar_profile (B.native.haar B.dg) (A.native.haar A.dg)
    B.continuous.measurable A.continuous.measurable (full_chamber B) (full_chamber A) h μ W k l

theorem classical (h : A.sig.kind = B.sig.kind.dual) (μ W : ℝ) :
    Integrable (model B.sig A.sig μ W ∘ coords B A) (B.dg.prod A.dg) ↔
    Margins B.sig A.sig B.sig.kind.alpha B.sig.kind.beta
      (first B.sig A.sig μ) (last B.sig A.sig W) := by
  have eq : profile B.sig A.sig μ W 0 0 = model B.sig A.sig μ W := by
    funext z
    simp [profile,poly]
  simpa only [eq] using classical_profile B A h μ W 0 0

end BMSZ.Analysis.Sharp
