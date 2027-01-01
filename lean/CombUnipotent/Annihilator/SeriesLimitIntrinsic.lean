import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitPair
import CombUnipotent.Annihilator.SeriesProbeIntrinsic

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}
open RealProducts
variable {B : Flag D} {R₀ : B.Roots} {Q₀ : R₀.Lattice} {n : ℕ}
variable {ι κ τ Δ β : Type} [Fintype ι] [DecidableEq ι]
open Filter Topology
variable {A₁ : SmoothGroup} {D₁ : LieData} {F₁ : RealFormData A₁ D₁} {S₁ : RealSetting F₁}
    {θ : Type} [Fintype β] {U₁ : β → Type} [∀ i, AddCommGroup (U₁ i)]
    [∀ i, Module ℂ (U₁ i)] [∀ i, FiniteDimensional ℂ (U₁ i)]

/-- Class independence from residual test limits. -/
theorem limit_intrinsic (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (r : L → β)
    (φ : β → τ → ℂ)
    (T₀ : τ → (ι → Bool) → KGroup Γ →ₗ[ℂ] ℂ)
    (u : L → Finset κ)
    (F₀ : L → κ → Finset ι)
    (w : L → κ → ℂ)
    (ht : ∀ i t s, ((reductionList M hf (f i)).map (fun a ↦ T₀ t s (irrBasis Γ a))).sum = φ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F₀ i k) s))
    (p : L → Δ)
    (A₀ : L → Finset ι)
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hsep : ∀ i j k, k ∈ u j → A₀ i = F₀ j k → p i = p j)
    (hn : ∀ i, probeWeight (A₀ i) (u i) (F₀ i) (w i) ≠ 0)
    (l₁ : Filter θ)
    [l₁.NeBot]
    (Y₁ : β → HCModule S₁)
    (hs₁ : ∀ i, (Y₁ i).Simple)
    (hd₁ : ∀ i j, (Y₁ i).Equivalent (Y₁ j) → i = j)
    (e₁ : ∀ i, U₁ i →ₗ[ℂ] (Y₁ i).M.V)
    (p₁ : ∀ i, (Y₁ i).M.V →ₗ[ℂ] U₁ i)
    (hp₁ : ∀ i x, p₁ i (e₁ i x) = x)
    (hn₁ : ∀ i, Nontrivial (U₁ i))
    (hL₁ : ∀ t, ∃ q : θ → τ, ∀ i, Tendsto (fun y ↦ φ i (q y)) l₁ (𝓝 (orderedTrace Y₁ e₁ p₁ i t))) :
    LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)) := by
  have hφ : LinearIndependent ℂ φ := limit_pair l₁ φ Y₁ hs₁ hd₁ e₁ p₁ hp₁ hn₁ hL₁
  exact probe_intrinsic M hf f r φ T₀ u F₀ w ht p A₀ hd hsep hn hφ

end BMSZ.Counting.Continuation.AV.Packet
