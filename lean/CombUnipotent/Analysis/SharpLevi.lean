import CombUnipotent.Analysis.SharpPrincipal

/-! # The compact centralizer preserves every inducing character -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical


open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open MeasureTheory.Measure Principal.Model
open SectionTen.InductionStep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K : Subgroup G} [CompactSpace K] {R : Signature} {n z : ℕ}
  (P : Presentation R B K n z)


def levi : Subgroup K := (ClassicalRoots.compactPart P.chart K).comap K.subtype

def transport (m : levi P) : B ≃ₜ* B where
  toFun b := ⟨(m.val:G) * (b:G) * (m.val:G)⁻¹,
    Subgroup.le_normalizer_iff.mp P.normal _ m.property _ b.property⟩
  invFun b := ⟨(m.val:G)⁻¹ * (b:G) * (m.val:G),by
    have h := Subgroup.le_normalizer_iff.mp P.normal _ (m⁻¹ : levi P).property _ b.property
    change (m.val:G)⁻¹ * (b:G) * ((m.val:G)⁻¹)⁻¹ ∈ B at h
    rwa [inv_inv] at h⟩
  left_inv b := by apply Subtype.ext; dsimp; group
  right_inv b := by apply Subtype.ext; dsimp; group
  map_mul' x y := by apply Subtype.ext; dsimp; group
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [MeasurableSpace G] [BorelSpace G] in
theorem levi_decomposition (m : levi P) (x : G) :
    (m.val:G) * x =
    (transport P m (P.iwasawa.β x) : G) * (↑(m.val * P.iwasawa.κ x) : G) := by
  change _ = (m.val:G) * (P.iwasawa.β x:G) * (m.val:G)⁻¹ * ((m.val:G) * (P.iwasawa.κ x:G))
  rw [mul_assoc ((m.val:G) * _),inv_mul_cancel_left,mul_assoc,P.iwasawa.reconstruct]

theorem levi_κ (m : levi P) (x : G) :
    (picture P).κ ((m.val:G)*x) = m.val * (picture P).κ x := by
  change P.iwasawa.κ _ = m.val * P.iwasawa.κ x
  rw [levi_decomposition P m x,P.iwasawa.read_κ]

theorem levi_j (m : levi P) (x : G) :
    (picture P).j ((m.val:G)*x) = (picture P).j x := by
  have := P.chart.local_B
  change P.iwasawa.weight _ = P.iwasawa.weight x
  rw [levi_decomposition P m x,ANCoordinates.weight,P.iwasawa.read_β,
    modular_auto P.chart.db,ANCoordinates.weight]

theorem levi_stable (s : ℝ) (g : G) {f : C(K,ℂ)} (hf : f ∈ Frame.sections (levi P)) :
    transform (picture P) s g f ∈ Frame.sections (levi P) := by
  intro m k
  rw [transform_apply,transform_apply,Subgroup.coe_mul,mul_assoc,levi_κ,hf m,
    multiplier,levi_j,multiplier]

end BMSZ.Analysis.Sharp
