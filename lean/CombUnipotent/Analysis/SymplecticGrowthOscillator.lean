import CombUnipotent.Analysis.SymplecticGrowthScale
import CombUnipotent.Analysis.SymplecticProjection

/-! # Uniform moderate growth on the actual oscillator in all six series -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open Real Weights

def Uniform {X G : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (w : G → ℝ) (a : G → X →L[ℂ] X) :=
  ∀ p : Seminorm ℂ X, Continuous p → ∃ (k : ℕ) (q : Seminorm ℂ X),
    Continuous q ∧ ∀ g x, p (a g x) ≤ w g ^ k * q x

def weight {G : Type*} {n : ℕ} (t : G → Coord n) := fun g ↦ exp (mass (t g))

theorem weight_one {G : Type*} {n : ℕ} (t : G → Coord n) (g : G) : 1 ≤ weight t g :=
  one_le_exp_iff.mpr (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

variable {l : ℕ}

theorem frame_control (p : Seminorm ℂ (Model l)) (hp : Continuous p) :
    ∃ (k : ℕ) (q : Seminorm ℂ (Model l)), Continuous q ∧
      ∀ {n m c z z' : ℕ} {t : Coord n} {T : Implementer l}
      (_F : Implementer.Frame (CompactFrame.oscillator l).atPoint T c z z' t (0 : Coord m))
      (x : Model l), p (T.op x) ≤ exp (mass t) ^ (c*(2*c*m+z')*k) * q x := by
  obtain ⟨r,hr,hr'⟩ := compact_control p hp
  obtain ⟨a,s,hs,hs'⟩ := scale_control r hr
  obtain ⟨q,hq,hq'⟩ := compact_control s hs
  refine ⟨a,q,hq,fun {n m c z z' t T} F x ↦ ?_⟩
  obtain ⟨ζ,hζ,he⟩ := F.operator
  have hm : ∑ i, F.w i = ((c*(2*c*m+z') : ℕ) : ℝ) * mass t := by
    rw [F.pair.right_zero F.sa F.sb.dual,Fintype.card_fin,Nat.cast_mul]
  let O := CompactFrame.oscillator l
  have hu := hr' F.j⁻¹ ((O.atPoint F.j).op (T.op x))
  rw [← O.mul,inv_mul_cancel,O.one,he,map_smul_eq_mul,hζ,one_mul] at hu
  refine (hu.trans (hs' F.w F.pair.nonneg _)).trans ?_
  rw [hm,exp_natCast_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_left (hq' _ _) (by positivity)

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S R : Signature} {t : G → Coord S.rank} {r : H → Coord R.rank}
  {X : Defining S t} {Y : Defining R r} {A : Oscillator (G × H) l}

theorem oscillator (D : DualPair X Y A) (hd : R.kind = S.kind.dual) :
    Uniform (weight t) (target A).act := by
  intro p hp
  obtain ⟨k,q,hq,hu⟩ := frame_control p hp
  refine ⟨S.copies*(2*S.copies*R.rank+R.zeroWeights)*k,q,hq,fun g x ↦ ?_⟩
  have h := (D.frames hd).frames (g,1)
  change Nonempty (Implementer.Frame (CompactFrame.oscillator l).atPoint
    (A.atPoint (g,1)) S.copies S.zeroWeights R.zeroWeights (t g) (r 1)) at h
  rw [Y.data.identity] at h
  exact hu h.some x

end RadialGrowth
end BMSZ.Analysis.Symplectic
