import CombUnipotent.LeviExtension.PairedSymbolExtraction
import CombUnipotent.LeviExtension.PairedResidualValue
import CombUnipotent.LeviExtension.PairedResidualEquations
import CombUnipotent.LeviExtension.SymbolResidualLeft
import CombUnipotent.LeviExtension.SymbolResidualRight
import CombUnipotent.LeviExtension.SymbolResidualPower
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # A power extraction yields the paired symbol and its residual equations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- A power extraction yields the paired symbol and its residual equations. -/
theorem paired_symbol_shape
    (hj : ∀ x y, j (x * y) = j x * j y)
    (ha : a ^ 3 = a)
    (hl : ∀ x, a * j x = 0)
    (hr : ∀ x, j x * a = 0)
    (hc : d * c = 1)
    (hu : u ^ n = 0)
    (hp : ((fun _ : G ↦ c), c₀) ∈ B)
    (hd : ((fun _ : G ↦ d), d₀) ∈ B)
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hX : pairedCoordinates B (symbol j a e c u) x) :
    ∃ q₀ : Ω ⊗[ℂ] Y,
      pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] e g a) q₀ ∧
      q₀ * (x - c₀ • q₀) = 0 ∧
      (x - c₀ • q₀) * q₀ = 0 ∧
      IsNilpotent (x - c₀ • q₀) := by
  have hq : pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] e g a)
      (d₀ ^ (2 * n + 1) • x ^ (2 * n + 1)) :=
    paired_symbol_extraction (j := j) (a := a) (e := e) (hj := hj) (ha := ha)
      (hl := hl) (hr := hr) (hc := hc) (hu := hu) (hd := hd) (hX := hX)
  have hpair : pairedCoordinates B (fun g : G ↦ act S (e g) (j.lTensor S u))
      (x - c₀ • (d₀ ^ (2 * n + 1) • x ^ (2 * n + 1))) :=
    paired_residual_value (j := j) (a := a) (e := e) (hp := hp) (hX := hX) (hq := hq)
  have hl' : ∀ g : G, ((1 : S) ⊗ₜ[ℂ] e g a) * act S (e g) (j.lTensor S u) = 0 :=
    fun g ↦ symbol_residual_left (j := j) (a := a) (e := e) (u := u) hl g
  have hr' : ∀ g : G, act S (e g) (j.lTensor S u) * ((1 : S) ⊗ₜ[ℂ] e g a) = 0 :=
    fun g ↦ symbol_residual_right (j := j) (a := a) (e := e) (u := u) hr g
  have hn' : ∀ g : G, (act S (e g) (j.lTensor S u)) ^ (2 * n + 1) = 0 :=
    fun g ↦ symbol_residual_power (j := j) (e := e) (u := u) (n := n) hj hu g
  refine ⟨d₀ ^ (2 * n + 1) • x ^ (2 * n + 1), hq, ?_⟩
  exact paired_residual_equations (h0 := h0) (hu := hq) (hv := hpair)
    (n := 2 * n + 1) (hl := hl') (hr := hr') (hn := hn')

end BMSZ.Theory.LeviExtension.Effective
