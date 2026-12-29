import CombUnipotent.Howe.JointFlagWeight
import CombUnipotent.Analysis.IntegralFockQuantization

/-!
# Coordinates for the normalized polynomial oscillator

Use the alternating form multiplied by the actual commutator
constant. The lowering vectors are dual to the raising vectors in
this normalization. The dimension check gives completeness.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}

structure Darboux (H : ClassicalSpace E) (ι : Type) [Fintype ι] where
  skew : H.ε = -1
  e : ι → E
  f : ι → E
  ee : ∀ i j, H.B (e i) (e j) = 0
  ff : ∀ i j, H.B (f i) (f j) = 0
  fe : ∀ i j, 2*I*H.B (f i) (e j) = if i = j then 1 else 0
  dim : finrank ℂ E = 2 * Fintype.card ι

variable (b : Darboux H ι)

def up (i : ι) : Dual ℂ E := (2*I) • H.B (b.f i)
def down (i : ι) : Dual ℂ E := (-2*I) • H.B (b.e i)

theorem up_e (i j : ι) : up b i (b.e j) = if i = j then 1 else 0 := b.fe i j

theorem down_f (i j : ι) : down b i (b.f j) = if i = j then 1 else 0 := by
  change -2*I*H.B (b.e i) (b.f j) = _
  rw [H.B_swap,b.skew,neg_one_mul,neg_mul,neg_mul_neg,b.fe]
  simp only [@eq_comm _ j i]

theorem up_f (i j : ι) : up b i (b.f j) = 0 := by simp [up,b.ff]
theorem down_e (i j : ι) : down b i (b.e j) = 0 := by simp [down,b.ee]

def synth : ((ι → ℂ) × (ι → ℂ)) →ₗ[ℂ] E where
  toFun p := (∑ i, p.1 i • b.e i) + ∑ i, p.2 i • b.f i
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c p := by simp [smul_add,smul_sum,smul_smul]

theorem up_synth (i : ι) (p : (ι → ℂ) × (ι → ℂ)) :
    up b i (synth b p) = p.1 i := by
  simp [synth,up_e,up_f]

theorem down_synth (i : ι) (p : (ι → ℂ) × (ι → ℂ)) :
    down b i (synth b p) = p.2 i := by
  simp [synth,down_e,down_f]

variable [FiniteDimensional ℂ E]

theorem synth_bijective : Function.Bijective (synth b) := by
  have hi : Function.Injective (synth b) := by
    intro x y h
    ext i
    · rw [← up_synth b i x,← up_synth b i y,h]
    · rw [← down_synth b i x,← down_synth b i y,h]
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := synth b) ?_).mp hi⟩
  rw [finrank_prod,finrank_pi,b.dim,two_mul]

theorem expand_skew (x : E) :
    (∑ i, up b i x • b.e i) + (∑ i, down b i x • b.f i) = x := by
  obtain ⟨p,rfl⟩ := (synth_bijective b).2 x
  simp only [up_synth,down_synth]
  rfl

end BMSZ.Howe.JointTest
