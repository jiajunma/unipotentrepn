import CombUnipotent.AC.ReesLatticeDegree
import CombUnipotent.AC.ReesLatticeFinite
import CombUnipotent.AC.ReesLatticePlane
import CombUnipotent.AC.ReesLatticeLowering
import CombUnipotent.AC.ReesCycleOperators

/-! # The cycle of a prescribed module from its compact lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift

open Homogeneous hiding Poly

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    {Y E : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup E] [Module ℂ E]
    (D₀ : Q.g →ₗ[ℂ] End Plane Y) (ρ₀ : G →* End Plane Y)
    {P : Submodule Plane Y} (hD : Preserves D₀ P) (hρ : Stable ρ₀ P)

set_option maxHeartbeats 3600000 in
/-- Evaluate a graded compact family along the inducing line. The comparison
uses the preferred module even when the ambient inclusion is not saturated
at the origin. Both classes and the punctured support test are retained. -/
theorem compact_cycle_limit (hK : ClassicalCover s)
    (hf : Module.Finite (part D₀) (overPart D₀ hD))
    (F₀ : ℕ → End ℂ Y) (hsum : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F₀ i y = y)
    (hg : CompactLift.Graded F₀ P)
    (hp : ∀ i : Fin 2, Raises F₀ (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ x, Raises F₀ (D₀ x))
    (ρ : G →* End ℂ E) (j : Y →ₗ[Plane] Plane ⊗[ℂ] E)
    (hj : Set.InjOn j P)
    (hjv : ∀ g y, j (ρ₀ g y) = (ρ g).lTensor Plane (j y))
    (hr : Rational s ρ) (ht : FiniteTypes ρ)
    (hl : ∀ x y, D₀ x * D₀ y - D₀ y * D₀ x = scalar Y Columns.t * D₀ (bracket x y))
    (he : ∀ g (x : Q.g),
      D₀ ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * ρ₀ g =
        ρ₀ g * D₀ x)
    (hk : ∀ c : Q.k, ∃ d : End Plane Y, (∀ y, d y ∈ translates ρ₀ y) ∧
      ∀ y, D₀ ⟨c.val,(Q.mem_k.mp c.prop).1⟩ y = Columns.t • d y)
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X)
    (e : Y →ₗ[ℂ] (ℤ → X))
    (ht' : ∀ x i, e (Columns.t • x) i = e x (i-1))
    (hs' : ∀ x, e (Columns.s • x) = 0)
    (hker : ∀ x ∈ P, e x = 0 →
      ∃ (n : ℕ) (y : Y), y ∈ P ∧ Columns.s • y = Columns.t ^ n • x)
    (hLie : ∀ a : Q.g, ∀ x i, e (D₀ a x) i = N.D a (e x (i-1)))
    (hv : ∀ g : G, ∀ x i, e (ρ₀ g x) i = N.K g (e x i))
    (hclear : ∀ z : ℤ → X, (Function.support z).Finite →
      ∃ (n : ℕ) (x : Y), x ∈ P ∧ ∀ i : ℤ, e x i = z (i-n))
    (hfin : ∀ x, (Function.support (e x)).Finite)
    (hslice : ∀ x ∈ P, ∀ i : ℤ,
      ∃ y ∈ P, e y = fun n : ℤ ↦ if n = i then e x i else 0) :
    cycleComparison (M := P) (A := End Plane P) s (latticePlane P)
      (latticeUnit ρ₀ hρ) (latticeLie D₀ hD) hK N := by
  have : Module.Finite (lieAlgebraPart (latticePlane P (MvPolynomial.X 0))
      (latticePlane P (MvPolynomial.X 1)) (latticeLie D₀ hD)) P :=
    lattice_finite D₀ hD hf
  let i : underlying (algebraMap ℂ (End Plane P)) (ModuleCat.of (End Plane P) P)
      →ₗ[ℂ] Plane ⊗[ℂ] E :=
    { toFun := fun x ↦ j (x : P).val
      map_add' := fun x y ↦ map_add j (x : P).val (y : P).val
      map_smul' := fun c x ↦ map_smul (j.restrictScalars ℂ) c (x : P).val }
  have hi : Function.Injective i :=
    fun x y e ↦ Subtype.ext (hj (x : P).prop (y : P).prop e)
  have hiP : ∀ r : Plane, ∀ x : P, i (latticePlane P r • x : P) = r • i x :=
    fun r x ↦ map_smul j r x.val
  have hiG : ∀ g x,
      i (operators (latticeUnit ρ₀ hρ) (ModuleCat.of (End Plane P) P) g x) =
        (ρ g).lTensor Plane (i x) := fun g x ↦ hjv g (x : P).val
  have hL := lattice_bracket D₀ hD bracket hl
  have hE := lattice_covariance D₀ hD ρ₀ hρ
    (fun g x ↦ ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩) he
  have hC : ∀ c : Q.k, ∃ d : P → P,
      (∀ x, latticeLie D₀ hD ⟨c.val,(Q.mem_k.mp c.prop).1⟩ x = Columns.t • d x) ∧
      ∀ x, d (Columns.s • x) = Columns.s • d x := by
    intro c
    obtain ⟨d,ht',he'⟩ := hk c
    exact lattice_lower D₀ hD ρ₀ hρ _ d ht' he'
  have hdeg := lattice_degree D₀ hD F₀ hsum hg hp hd

  let e' : underlying (algebraMap ℂ (End Plane P)) (ModuleCat.of (End Plane P) P)
      →ₗ[ℂ] (ℤ → X) :=
    { toFun := fun x ↦ e (x : P).val
      map_add' := fun x y ↦ map_add e (x : P).val (y : P).val
      map_smul' := fun c x ↦ map_smul e c (x : P).val }
  have hker' : ∀ x : P, e' x = 0 →
      ∃ (n : ℕ) (y : P), latticePlane P Columns.s • y =
        (latticePlane P Columns.t) ^ n • x := by
    intro x hx
    obtain ⟨n,y,hy,he⟩ := hker x.val x.prop hx
    refine ⟨n,⟨y,hy⟩,?_⟩
    rw [← map_pow]
    exact Subtype.ext he
  have hclear' : ∀ z : ℤ → X, (Function.support z).Finite →
      ∃ (n : ℕ) (x : P), ∀ i : ℤ, e' x i = z (i-n) := by
    intro z hz
    obtain ⟨n,x,hx,he⟩ := hclear z hz
    exact ⟨n,⟨x,hx⟩,he⟩
  have hslice' : ∀ x : P, ∀ i : ℤ,
      (fun n : ℤ ↦ if n = i then e' x i else 0) ∈ e'.range := by
    intro x i
    obtain ⟨y,hy,he⟩ := hslice x.val x.prop i
    exact ⟨⟨y,hy⟩,he⟩
  have answer := cycle_operators (M := P) (A := End Plane P) (E := E)
    s (latticePlane P) (latticePlane_commute P) (latticeUnit ρ₀ hρ)
    (latticeLie D₀ hD) ρ i hK hi hiP hiG hr ht hL hE hC hdeg N e'
    (fun x ↦ ht' x.val) (fun x ↦ hs' x.val) hker' (fun a x ↦ hLie a x.val)
    (fun g x ↦ hv g x.val) hclear' (fun x ↦ hfin x.val) hslice'
  exact answer

end BMSZ.AC.Rees
