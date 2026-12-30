import CombUnipotent.AC.ReesCompactCycleLimit
import CombUnipotent.LeviExtension.FullFibreCoefficients
import CombUnipotent.LeviExtension.InducingKernel
import CombUnipotent.LeviExtension.InducingOnto
import CombUnipotent.LeviExtension.InducingFiniteness
import CombUnipotent.LeviExtension.InducingClear

/-! # Compact specialization from the finite symbol and shifted blocks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)


open Analysis.SectionTen.HarishChandra Punctured
open scoped TensorProduct

variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {F : ℕ → End ℂ Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}
  {Z : Type} [AddCommGroup Z] [Module ℂ Z]

set_option maxHeartbeats 4800000 in
/-- Construct the lattice, its two block covers and the specialization on the
full local fibre. The hypotheses refer to the ambient action and the symbol
at the unit point on the symbol axis. In particular no map from the chosen
lattice onto the inducing module, or assertion about its kernel, is needed. -/
theorem cycle_of_symbol [FiniteDimensional ℂ V]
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
    (h : Module.Finite (part E.D) (symbolPoint E.D)) :
    E.ambient.fibre.FiniteLength ∧ ∃ P : Submodule Plane Y, ∃ (hD : Preserves E.D P)
      (hρ : Stable E.ρ P), CompactLift.Graded F P ∧
      IsNoetherian (part E.D) (overPart E.D hD) ∧ (∀ j, Both (π j) P) ∧
      Rees.cycleComparison (M := P) (A := End Plane P) s (Rees.latticePlane P)
        (Rees.latticeUnit E.ρ hρ) (Rees.latticeLie E.D hD) hK E.ambient.fibre := by
  have hF := inducing_projections hf hS
  have hw := homogeneous_spans hF hsum
  have hcov : ∀ g x, ∃ w, ∀ y, E.ρ g (E.D x y) = E.D w (E.ρ g y) :=
    fun g x ↦ ⟨⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩,
      fun y ↦ (DFunLike.congr_fun (he g x) y).symm⟩
  obtain ⟨hL,P,hD,_,hg,hρ,hproj,hfin,hNoeth,hboth⟩ :=
    E.family_of_symbol C (finite_compact_span E.ρ ρ j hj hjv hr) hk hcov
      (fun x y ↦ ⟨bracket x y,hl x y⟩) hK hi hf hb ho hx hw hp hd d hπ h
  have hb' (k) := hproj (fun y ↦ b k (π k y)) (ho k)
  have honto := inducing_onto E.fullValue (E.full_onto (b := b) C hx)
    E.full_t E.full_s hS hb' hboth
  have hker := kernel_inducing_axis E.fullValue
    (fun k ↦ E.coordinates (stable_bot E.ρ) E.zero_stable (d k)) hf
    (fun k ↦ E.full_coords (d k) (π k) (hπ k)) hsum hS hb' hboth
  have answer := Rees.compact_cycle_limit s E.D E.ρ hD hρ hK hfin F hsum hg hp hd
    ρ j hj.injOn hjv hr ht hl he hcompact E.ambient.fibre (inducingCoefficients F E.fullValue)
    (E.full_shift (hp 0)) (E.full_zero (hp 1)) hker (E.full_scaled_lie hd)
    (E.full_scaled_compact hk) (clear_inducing_axis E.fullValue hF hsum hg (hp 0) E.full_t honto)
    (inducing_support E.fullValue hF hsum) (inducing_slice E.fullValue hF hg)
  exact ⟨hL,P,hD,hρ,hg,hNoeth,hboth,answer⟩

end BMSZ.Theory.LeviExtension.LocalEvaluation
