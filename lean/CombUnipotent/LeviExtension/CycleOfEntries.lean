import CombUnipotent.LeviExtension.CycleOfSymbol
import CombUnipotent.LeviExtension.FiniteOnImage
import CombUnipotent.LeviExtension.PointKernel

/-! # The full local fibre from regular sections and the scaled derivatives -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)


open BMSZ.Orbit BMSZ.Orbit.Isotropic CompactBase
open Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Punctured
open scoped TensorProduct

variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {F : ℕ → End ℂ Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}
  {Z : Type} [AddCommGroup Z] [Module ℂ Z]

variable {U : Submodule ℂ V} {N : Type} [AddCommGroup N] [Module ℂ N]
    [Module (Poly (middle Q U)) N] [IsScalarTower ℂ (Poly (middle Q U)) N]
    [Module.Finite (Poly (middle Q U)) N]

set_option maxHeartbeats 4800000 in
/-- The full cycle comparison using the two values of the scaled derivative.
Only row readings on the symbol are needed, with no finiteness, kernel or
surjectivity input for the unit evaluation. -/
theorem cycle_of_entries [FiniteDimensional ℂ V]
    (C : E.ambient.ConstantSections Scalars)
    (hK : ClassicalCover s) (hi : FiniteTypes E.ambient.fibre.K)
    (ρ : G →* End ℂ Z) (j : Y →ₗ[Plane] Plane ⊗[ℂ] Z)
    (hj : Function.Injective j)
    (hjv : ∀ g y, j (E.ρ g y) = (ρ g).lTensor Plane (j y))
    (hr : Rational s ρ) (ht : FiniteTypes ρ)
    (hl : ∀ x y, E.D x * E.D y - E.D y * E.D x = scalar Y t * E.D (bracket x y))
    (he : ∀ g (x : Q.g), E.D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ *
      E.ρ g = E.ρ g * E.D x)
    (hcompact : ∀ c : Q.k, ∃ d : End Plane Y, (∀ y, d y ∈ translates E.ρ y) ∧
      ∀ y, E.D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ y = t • d y)
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hsum : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (hb : ∀ j p, π j (b j p) = p)
    (ho : ∀ j y, b j (π j y) ∈ translates E.ρ y)
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (E.column (b j))))
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ a, Raises F (E.D a))
    (d : ∀ j, X →ₗ[Scalars] (ι j → Scalars))
    (hπ : ∀ j y i, d j (E.e y) i = coeffMap (atFibre (π j y i)))
    (hU : Isotropic Q U) {H : Subgroup G}
    (hlev : levi s U ⊓ s.realCompact ≤ H) (D : H → End ℂ N)
    (hinj : ∀ h, Function.Injective (D h))
    (hon : Mixed.OnSlice hU.adapted.space N)
    (hnil : ∀ y ∈ Symbols.support hU.adapted.space N, IsNilpotent y)
    (σ : Y →ₗ[ℂ] (G → N))
    (hreg : ∀ y, σ y ∈ Effective.regular (CoverRing.ring s) N)
    (hright : ∀ y k (h : H), σ y (k * h.val) = D h (σ y k))
    (hzero : ∀ y, σ (t • y) = 0) (hone : ∀ y, σ (Columns.s • y) = σ y)
    (c : ∀ j, (G → N) →ₗ[ℂ] (ι j → ℂ))
    (hc : ∀ j y i, c j (σ y) i = MvPolynomial.eval ![0,1] (π j y i))
    (hsymbol : ∀ l : Coordinate V, ∃ z, ∀ y k, σ (E.D z y) k =
      l ((s.rep k).conj (grading hU)) • σ y k +
        (MvPolynomial.X ((l.comp (s.rep k).conj.toLinearMap).comp (middleLift hU)) :
          Poly (middle Q U)) • σ y k) :
    E.ambient.fibre.FiniteLength ∧ ∃ P : Submodule Plane Y, ∃ (hD : Preserves E.D P)
      (hρ : Stable E.ρ P), CompactLift.Graded F P ∧
      IsNoetherian (part E.D) (overPart E.D hD) ∧ (∀ j, Both (π j) P) ∧
      Rees.cycleComparison (M := P) (A := End Plane P) s (Rees.latticePlane P)
        (Rees.latticeUnit E.ρ hρ) (Rees.latticeLie E.D hD) hK E.ambient.fibre := by
  have hker := point_kernel σ hS hzero hone c hc
  have hfin := Effective.finite_on_image hU hK hlev D hinj hon hnil E.D σ hreg hright
    hker hsymbol
  have answer := E.cycle_of_symbol C hK hi ρ j hj hjv hr ht hl he hcompact hk hsum hS
    hf hb ho hx hp hd d hπ hfin
  exact answer

end BMSZ.Theory.LeviExtension.LocalEvaluation
