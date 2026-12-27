import CombUnipotent.Analysis.SymplecticBlocks

/-! # Multiplicativity of the corrected compact vacuum characters -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace Two
open Heisenberg.TensorIdentification OrthogonalSum

variable {G H L Y : Type*} [Group G] [Group H] [Group L] [Group Y]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {A : Defining S t} {X : Defining T r} {D : Defining R s} {Z : Defining U u}
  {j : G →* L} {ι : Y →* L}


/-- The target determinant occurs with the inverse sign. -/
def zeta (a : CompactLine A) (b : CompactLine X) (h : H) (g : G) :=
  a.value h ^ (-exponent S.kind (imbalance T)) * b.value g ^ exponent T.kind (imbalance S)

theorem exponent_zero {k : Kind} {v : ℤ} (h : ¬unitaryGrade k) : exponent k v = 0 := by
  cases k <;> simp_all [exponent,unitaryGrade]

theorem exponent_balanced (k : Kind) (h : S.p = S.q) : exponent k (imbalance S) = 0 := by
  cases k <;> simp [exponent,imbalance,h]

theorem imbalance_ambient (a : ActualExtension.Ambient T U R) :
    imbalance R = imbalance U - imbalance T := by
  unfold imbalance
  rw [a.left,a.right]
  omega

theorem exponent_ambient (a : ActualExtension.Ambient T U R) (ht : T.kind = S.kind.dual)
    (hu : U.kind = S.kind.dual) :
    exponent S.kind (imbalance R) =
      exponent S.kind (imbalance U) - exponent S.kind (imbalance T) := by
  have h₁ := T.valid
  have h₂ := U.valid
  rw [ht] at h₁
  rw [hu] at h₂
  rw [imbalance_ambient a]
  cases h : S.kind <;> simp only [h,Kind.dual,Valid,exponent,imbalance] at h₁ h₂ ⊢ <;> omega

theorem ambient_kind (a : ActualExtension.Ambient T U R) (ht : unitaryGrade T.kind) :
    R.kind = T.kind := by
  rcases a.kinds with h|h
  · have ho := h.2.1
    unfold ActualExtension.orth at ho
    unfold unitaryGrade at ht
    grind
  · exact h.1

theorem ambient_inactive (a : ActualExtension.Ambient T U R) (ht : ¬unitaryGrade T.kind) :
    ¬unitaryGrade R.kind := by
  rcases a.kinds with h|h
  · have ho := h.1
    unfold ActualExtension.orth at ho
    unfold unitaryGrade
    grind
  · rwa [h.1]

theorem zeta_product (a : CompactLine A) (b : CompactLine X)
    (c : CompactLine Z) (d : CompactLine D)
    (P : Blocks X Z D j ι) (e : ActualExtension.Ambient T U R) (ht : T.kind = S.kind.dual)
    (hu : U.kind = S.kind.dual)
    {g : G} {y : Y} {h : H} (hg : g ∈ Kernel.compact X.data.rep)
    (hy : y ∈ Kernel.compact Z.data.rep) (hh : h ∈ Kernel.compact A.data.rep) :
    zeta d a (j g * ι y) h = zeta a b h g * zeta c a y h := by
  have he : U.kind = T.kind := hu.trans ht.symm
  unfold zeta
  rw [exponent_ambient e ht hu,zpow_sub₀ (a.ne hh),he]
  by_cases ht' : unitaryGrade T.kind
  · have hr := ambient_kind e ht'
    rw [hr,P.line b c d ht' he hr hg hy,mul_zpow,inv_zpow,zpow_neg,zpow_neg,zpow_neg,
      inv_inv]
    ring
  · rw [exponent_zero ht',exponent_zero (ambient_inactive e ht')]
    simp only [neg_zero,zpow_zero,one_mul,zpow_neg,div_eq_mul_inv,mul_comm]

theorem zeta_one_balanced (a : CompactLine A) (b : CompactLine X)
    (h : S.p = S.q) (g : G) : zeta a b 1 g = 1 := by
  rw [zeta,a.one,one_zpow,exponent_balanced _ h,zpow_zero,mul_one]


end Two
end BMSZ.Analysis.Symplectic
