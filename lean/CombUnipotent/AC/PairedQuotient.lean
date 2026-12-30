import CombUnipotent.AC.PairedLifting

/-! # Lifting invariant classes in the quotient word filtration -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {G : Set (Module.End ℂ E)}
  {T U : Type} [AddCommGroup T] [Module ℂ T] [Ring U] [Algebra ℂ U]
  (p : D →ₗ[ℂ] T) (μ : U →ₐ[ℂ] D) (V : Submodule ℂ U)

/-- Invariance of a specified representative modulo the kernel. -/
def FixedClass (G : Set (Module.End ℂ E)) (p : D →ₗ[ℂ] T) (x : D) : Prop :=
  ∀ g ∈ G, ∀ f : D →ₐ[ℂ] D, (∀ y, f (a.gen y) = a.gen (g y)) → p (f x) = p x

/-- The invariant part of the filtered image, expressed on representatives. -/
def invariantPiece (G : Set (Module.End ℂ E)) (p : D →ₗ[ℂ] T) (n : ℕ) : Set T :=
  {z | ∃ x ∈ a.piece n, FixedClass a G p x ∧ p x = z}

variable [FiniteDimensional ℂ E] [Nontrivial D]
  (hB : B.Nondegenerate) (full : a.algebra = ⊤)
  (hg : ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y)
  (q : QuadraticInvariants G)
  (h1 : 1 ≤ V.map μ.toLinearMap) (hv : V.map μ.toLinearMap ≤ a.piece 2)
  (hf : V.map μ.toLinearMap ≤ (a.fixed G).toSubmodule)
  (hd : invariant G 2 ≤ (V.map μ.toLinearMap).map (a.symbol 2))
  (av : ∀ n x, x ∈ a.piece n → FixedClass a G p x →
    ∃ y ∈ a.piece n, y ∈ a.fixed G ∧ p y = p x)

include hB full hg q h1 hv hf hd av in
theorem lift_iff (n : ℕ) (z : T) :
    z ∈ invariantPiece a G p n ↔ ∃ u ∈ V^(n/2), p (μ u) = z := by
  constructor
  · rintro ⟨x,hx,fx,rfl⟩
    obtain ⟨y,hy,fy,ey⟩ := av n x hx fx
    have h := fixed_lift a _ hB full hg q h1 hv hf hd hy fy
    rw [← Submodule.map_pow V μ] at h
    obtain ⟨u,hu,rfl⟩ := h
    exact ⟨u,hu,ey⟩
  rintro ⟨u,hu,rfl⟩
  have hy : μ u ∈ (V.map μ.toLinearMap)^(n/2) := by
    rw [← Submodule.map_pow V μ]
    exact ⟨u,hu,rfl⟩
  refine ⟨μ u,a.increasing (show 2*(n/2) ≤ n by omega) (word_degree a _ hv _ hy),?_,rfl⟩
  have he : μ u ∈ a.fixed G := word_fixed a _ hf _ hy
  exact fun g hg f e ↦ congrArg p (he g hg f e)

include hB full hg q h1 hv hf hd av in
theorem paired_lift (i : ℕ) :
    let R := (V^i).map (p.comp μ.toLinearMap)
    invariantPiece a G p (2*i) = (R : Set T) ∧
      invariantPiece a G p (2*i+1) = (R : Set T) := by
  constructor <;> apply Set.ext <;> intro z <;>
    rw [lift_iff a p μ V hB full hg q h1 hv hf hd av]
  · rw [show 2*i/2 = i by omega]
    rfl
  rw [show (2*i+1)/2 = i by omega]
  rfl

end BMSZ.AC.IdealTransfer
