import CombUnipotent.Theory.SiegelMinorWords

/-! # Matrix entries and pointwise products on the specified section model -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable {χ : R.native.K →* ℂ} {D : Components L χ} {b : Bool}
  {A₀ : Operators D b} {V W : Submodule ℂ L.X} {n N : ℕ} {x : Fin n → ℕ} {j : Fin n}

def read : L.X →ₗ[ℂ] (R.native.K → ℂ) where
  toFun v := B.compact v
  map_add' v w := by ext1 a; rw [map_add,add_apply]; rfl
  map_smul' c v := by ext1 a; rw [map_smul,smul_apply]; rfl

def values (V : Submodule ℂ L.X) : Submodule ℂ (R.native.K → ℂ) := V.map (read B)

theorem recover (h : values B V ≤ values B W) : V ≤ W := by
  intro v hv
  obtain ⟨w,hw,he⟩ := h (show read B v ∈ values B V from ⟨v,hv,rfl⟩)
  have he' : w = v := B.inj (by ext1 k; exact congrFun he k)
  rwa [← he']

/-- A pointwise multiplier on the compact realization. -/
def Multiplier (A₀ : Operators D b) (f : R.native.K → ℂ) : Prop :=
  ∃ M ∈ A₀.ops, ∀ v a, B.compact (M v) a = f a * B.compact v a

theorem multiply {f g : R.native.K → ℂ} (hf : Multiplier B A₀ f) (hg : g ∈ values B V) :
    (fun a ↦ f a * g a) ∈ values B (products A₀.ops V) := by
  obtain ⟨M,hm,he⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨M v,Submodule.subset_span ⟨M,hm,v,hv,rfl⟩,funext (he v)⟩

/-- The initial $n$ columns of the standard unitary matrix in the
compact group realization. Other columns are ignored. -/
structure Columns (A₀ : Operators D b) (n : ℕ) where
  rows : ℕ
  g : R.native.K → Matrix (Fin rows) ℕ ℂ
  orthogonal : ∀ a r, r < n → ∀ j ≤ r,
    ∑ v, conj (g a v r) * g a v j = if r = j then 1 else 0
  direct : ∀ v j, j < n → Multiplier B A₀ (fun a ↦ g a v j)
  adjoint : ∀ v j, j < n → Multiplier B A₀ (fun a ↦ conj (g a v j))

namespace Columns
variable {B} (G : Columns B A₀ n)

def basis (x : Fin n → ℕ) (N : ℕ) (r : ℕ → ℕ → Fin G.rows) (a : R.native.K) : ℂ :=
  SiegelComponent.mask χ a * word (G.g a) r x N

/-- A right translation preserving the chosen component and the
coordinate multipliers. In the group model every element of the
component kernel supplies one. -/
structure Translation where
  k : R.native.K
  kernel : χ k = 1
  direct : ∀ v j, j < n → Multiplier B A₀ (fun a ↦ G.g (a*k) v j)
  adjoint : ∀ v j, j < n → Multiplier B A₀ (fun a ↦ conj (G.g (a*k) v j))

def orbit (x : Fin n → ℕ) (N : ℕ)
    (p : G.Translation × (ℕ → ℕ → Fin G.rows)) (a : R.native.K) : ℂ :=
  G.basis x N p.2 (a*p.1.k)

/-- All matrix coefficients, obtained by translating the highest
column vector as well as varying its row functionals. -/
def shape (x : Fin n → ℕ) (V : Submodule ℂ L.X) : Prop :=
  ∀ N, (∀ i, x i ≤ N) → values B V = Submodule.span ℂ (Set.range (G.orbit x N))

theorem member (h : G.shape x V) (hb : ∀ i, x i ≤ N) (t : G.Translation)
    (r : ℕ → ℕ → Fin G.rows) :
    G.orbit x N (t,r) ∈ values B V := by
  rw [h N hb]
  exact Submodule.subset_span (Set.mem_range_self _)

end Columns

end BMSZ.Theory.SiegelMinor
