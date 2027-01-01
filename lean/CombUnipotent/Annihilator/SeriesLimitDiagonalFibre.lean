import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Monoid
import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesLimitCoordinates
import CombUnipotent.Annihilator.SeriesProbeFibre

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

/-- Classification with the residual limit on the finite window bases. -/
theorem limit_diagonal_fibre [Finite L]
    (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hR : ∀ i (k : List Γ), PairSeries (f i) M.obj ⊤ k → ∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R (f i) x)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over (c.χ (lam + μ.val)) J → J = I)
    (hg : ∀ i, Generalized (c.χ (lam + μ.val)) (f i).M)
    (hz : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I)
    (hI : Over (c.χ (lam + μ.val)) I)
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
    (hD₁ : ∀ t : D₁.U × S₁.K.G, ∃ (q : θ → τ) (a : ∀ i, θ → Module.End ℂ (U₁ i)),
      (∀ i y, φ i (q y) = LinearMap.trace ℂ (U₁ i) (a i y)) ∧
      ∀ i j, Tendsto (fun y ↦ (finBasis ℂ (U₁ i)).repr (a i y (finBasis ℂ (U₁ i) j)) j) l₁
        (𝓝 ((finBasis ℂ (U₁ i)).repr (p₁ i ((orderedTuple Y₁ t i) (e₁ i (finBasis ℂ (U₁ i) j)))) j)))
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (ha : ∀ i x, R (f i) x ≤ 1)
    (hs : ∀ i j a, reductionOccurs M (f i) a → reductionOccurs M (f j) a → ∀ x, 0 < R (f i) x ↔ 0 < R (f j) x)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x)
    (hb : Nat.card (irreducibles M c lam (D.pbw.variety I) μ) ≤ Nat.card L) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : L ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  have hφ : LinearIndependent ℂ φ :=
    limit_coordinates l₁ φ Y₁ hs₁ hd₁ e₁ p₁ hp₁ hn₁ hD₁
  exact probe_fibre M c lam μ hf f R hR hc hu hg hz hv hI r φ T₀ u F₀ w ht p A₀ hd hsep hn hφ ho ha hs hp hb

end BMSZ.Counting.Continuation.AV.Packet
