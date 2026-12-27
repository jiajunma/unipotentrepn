import CombUnipotent.Analysis.StarCompactTarget

/-! # Admissibility and compact convolution on each side of Lemma 7.9 -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {K H : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K → H}
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V}
  {τ : H → W →L[ℂ] W} {ρ : H → Z →L[ℂ] Z}

structure CompactPair (dk : Measure K) (i : K → H)
    (π : H → U →L[ℂ] U) (σ : H → V →L[ℂ] V) (B : Pairing U V) : Prop where
  paired : QuotientDual.Paired π σ B
  weak : Accepts dk i σ {κ | Continuous κ}
  strong : ∀ v, Continuous fun k ↦ σ (i k) v
  one : ∀ v, σ (i 1) v = v

structure CompactSource (dk : Measure K) (i : K → H)
    (π : H → U →L[ℂ] U) (σ : H → V →L[ℂ] V) (B : Pairing U V) : Prop
    extends CompactPair dk i π σ B where
  finite : Admissible dk i π
  inverse : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x

variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk]

theorem CompactSource.compare [dk.IsOpenPosMeasure]
    (b : CompactSource dk i π σ B) (c : CompactPair dk i τ ρ C)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)
    (hf : Function.Injective f) (he : ∀ h x, f (π h x) = τ h (f x)) :
    Exhausts f B C :=
  exhausts b.paired c.paired he b.finite b.weak c.weak hf hsep b.strong c.strong b.one c.one

section
variable {ι : Type*} [Fintype ι] {U V : ι → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] [∀ j, TopologicalSpace (U j)]
  [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, TopologicalSpace (V j)]
  {B : ∀ j, Pairing (U j) (V j)}
  {π : ∀ j, H → U j →L[ℂ] U j} {σ : ∀ j, H → V j →L[ℂ] V j}

open IntegralTests

theorem CompactPair.sum (b : ∀ j, CompactPair dk i (π j) (σ j) (B j)) :
    CompactPair dk i (piAct π) (piAct σ) (sumPair B) where
  paired := paired_sum fun j ↦ (b j).paired
  weak := accepts_sum (fun j ↦ (b j).strong) (fun j ↦ (b j).weak)
  strong := strong_sum fun j ↦ (b j).strong
  one v := funext fun j ↦ (b j).one (v j)

theorem CompactSource.sum (b : ∀ j, CompactSource dk i (π j) (σ j) (B j)) :
    CompactSource dk i (piAct π) (piAct σ) (sumPair B) where
  toCompactPair := CompactPair.sum fun j ↦ (b j).toCompactPair
  finite := admissible_sum (fun j ↦ (b j).inverse) fun j ↦ (b j).finite
  inverse x := continuous_pi fun j ↦ (b j).inverse (x j)
end

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]
  {σ : H → V →L[ℂ] V} {B : Pairing U V}

theorem CompactPair.of_complete [SecondCountableTopology K]
    (b : QuotientDual.Paired π σ B) (hs : ∀ v, Continuous fun k ↦ σ (i k) v)
    (ho : ∀ v, σ (i 1) v = v) :
    CompactPair dk i π σ B :=
  ⟨b,accepts_compact hs,hs,ho⟩
end
end BMSZ.Analysis.StarExact
