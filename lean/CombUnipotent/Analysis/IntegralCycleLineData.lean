import CombUnipotent.Analysis.IntegralCycleWeak

/-! # The multiplicity-free case requires character data only on actual lines -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {xs : DualPart} {b : Kind} (A : Indexed s (source D xs))
variable {K : Type*} {ρ : K → G} {r : ℕ} [IsNoetherian (Poly W) M]
  (hc : Covers s ρ) (ha : d.Algebraic) (hm : power M (input D xs) r = ⊥)

include ha hm in
theorem Indexed.small (hn : Normal s η)
    (hw : ∀ i : (source D xs).points,
      forget (((A.reduced hn).associated hc).value (u ∘ ρ)) i ≤ 1)
    (n : ℕ) (h : n < r) (i : (source D xs).points) :
    let y := (source D xs).matrix i
    Subsingleton (Fibre (Layer M (input D xs) n) y) ∨
      ∃ χ, Nonempty (Line (d.layer (preserves d xs) n) y χ) := by
  have : Module.Finite (Poly W) (power M (input D xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact line_of_small _ ((A.layer_le hn hc ha hm i h).trans (hw i))

/-- Character condition restricted to the nonzero one-dimensional fibres. -/
def LineData (η : G →* ℂ) (b : Kind) (xs : DualPart) (d : Polarized.Compatible s u)
    (P : ∀ {y : Module.End ℂ W} {E : ILS} {χ : G → ℂ}, Reading s y E η χ → Prop) :=
  ∀ i : (source D xs).points, let y := (source D xs).matrix i
    ∀ (χ : G → ℂ), Line d y χ → ∃ (E : ILS) (r : Reading s y E η χ),
      P r ∧ Fits D y E ∧ MYD.Typed b.dual E

include ha hm
theorem ordinary_lines (γ : RootType) (hn : Normal s η)
    (hw : ∀ i : (source D xs).points,
      forget (((A.reduced hn).associated hc).value (u ∘ ρ)) i ≤ 1)
    (h : ∀ n < r, LineData η (ordinary γ) xs (d.layer (preserves d xs) n)
      (fun R ↦ Admissible R γ)) :
    ∀ n < r, OrdinaryLines η γ xs (d.layer (preserves d xs) n) := by
  intro n hl i
  rcases A.small hc ha hm hn hw n hl i with h₀|⟨χ,⟨L⟩⟩
  · exact Or.inl h₀
  obtain ⟨E,r,hE⟩ := h n hl i χ L
  exact Or.inr ⟨E,χ,r,⟨L⟩,hE⟩

theorem star_lines (hn : Normal s 1)
    (hw : ∀ i : (source D xs).points,
      forget (((A.reduced hn).associated hc).value (u ∘ ρ)) i ≤ 1)
    (h : ∀ n < r, LineData 1 b xs (d.layer (preserves d xs) n) LinearAdmissible) :
    ∀ n < r, StarLines b xs (d.layer (preserves d xs) n) := by
  intro n hl i
  rcases A.small hc ha hm hn hw n hl i with h₀|⟨χ,⟨L⟩⟩
  · exact Or.inl h₀
  obtain ⟨E,r,hE⟩ := h n hl i χ L
  exact Or.inr ⟨E,χ,r,⟨L⟩,hE⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
