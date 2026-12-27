import CombUnipotent.Analysis.SymplecticQuotient
import CombUnipotent.Analysis.QuotientDualCoordinates

/-! # The three oscillator charts in Proposition 7.4 -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}

def swap (B : Oscillator (H × G) l) : Oscillator (G × H) l where
  atPoint a := B.atPoint a.swap
  one := B.one
  mul g h := B.mul g.swap h.swap
  strong x := (B.strong x).comp continuous_swap

def swapMove (B : Oscillator (H × G) l) : Move (B.coeff ∘ Prod.swap) 1 :=
  (swap B).move

def firstChart (h : T.kind = S.kind.dual)
    (D : Oscillator.CartanFrames K B S.copies S.zeroWeights T.zeroWeights
      (t ∘ Prod.fst) (r ∘ Prod.snd)) :
    OscillatorChart K l B.coeff S.kind.mult S.dim T.dim (t ∘ Prod.fst) (r ∘ Prod.snd) := by
  have d := D.chart
  rw [weights_dim S,dual_copies h,weights_dim T,T.copies_eq,h,Kind.dual_mult] at d
  exact d

def lastChart (h : S.kind = U.kind.dual)
    (D : Oscillator.CartanFrames K' C U.copies U.zeroWeights S.zeroWeights
      (u ∘ Prod.fst) (t ∘ Prod.snd)) (he : u 1 = 0) :
    OscillatorChart K' m (fun x ↦ C.coeff (1,x)) S.kind.mult S.dim U.dim t
      (fun _ ↦ (0 : Coord 0)) where
  op := (firstChart h D).op
  cont := (firstChart h D).cont
  u := (firstChart h D).u
  v := (firstChart h D).v
  model x y v := by
    obtain ⟨w,z,k,j,hw,hz,hv⟩ := (firstChart h D).model (1,x) y v
    refine ⟨w,z,k,j,?_,hz,hv⟩
    simp only [Function.comp_apply,he] at hw
    rw [hw,h,Kind.dual_mult]
    apply neg_injective
    apply (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
    rw [weightSum_joint,weightSum_joint]
    simp [Analysis.joint,mass,mixed,abs_nonneg]

def doubledChart (h : R.copies = S.copies) (hd : (R.dim : ℝ) = (T.dim : ℝ) + U.dim)
    (X : TensorIdentification.Product l m ≃L[ℂ] Model n)
    (D : Oscillator.CartanFrames K₀ O R.copies R.zeroWeights S.zeroWeights
      (s ∘ Prod.fst) (t ∘ Prod.snd)) :
    OscillatorChart K₀ n (TensorIdentification.coeff X O) S.kind.mult
      (T.dim + (U.dim : ℝ)) S.dim (s ∘ Prod.fst) (t ∘ Prod.snd) := by
  have d := TensorIdentification.chart X O D
  rw [weights_dim R,h,weights_dim S,S.copies_eq,hd] at d
  exact d

end BMSZ.Analysis.Symplectic
