import CombUnipotent.AC.BalancedMove
import CombUnipotent.AC.GraphCokernel

/-! # Averaging after imposing all source polynomial relations -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {M N : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {u : G → M →+ M} {v : G → N →+ N}
  (d : Compatible s u) (e : Compatible s v)
  {xs : DualPart} (c : Polarized P Q xs α β)

open TensorProduct

theorem move_coefficients (hs : ClassicalCover s) (hr : Rational s (compactOp d)) :
    Compact.Coefficients s (move Z d) := by
  have ha := Mixed.local_of_rational (Z.source_rational hs)
  have hb := Compact.of_local (Mixed.local_of_rational hr)
  let f := (Graph.balance ℂ (Coordinate V) (Pol ι) M).restrictScalars ℂ
  intro z l
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    have he := hb.tmul ha p y (l.comp f)
    simp only [f,LinearMap.comp_apply,LinearMap.restrictScalars_apply,Graph.balance_tmul] at he
    exact he
  | add _ _ hx hy =>
    simp only [map_add]
    exact (CoverRing.ring s).add_mem hx hy

theorem move_strict (hs : ClassicalCover s) (hr : Rational s (compactOp d)) :
    Compact.Strict (move Z d) :=
  (move_coefficients Z d hs hr).strict hs (move_mul Z d)

include c in
theorem move_delta :
    Compact.delta (move Z d) =
      (diagonal (Poly V) (Poly W) a u).restrictScalars ℂ := by
  apply le_antisymm
  · refine Compact.inside_le _ fun g z ht ↦ ?_
    clear ht
    change move Z d g z - z ∈ diagonal (Poly V) (Poly W) a u
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (diagonal (Poly V) (Poly W) a u).mkQ (move Z d g z - z) = 0
    rw [map_sub,sub_eq_zero]
    induction z using TensorProduct.inductionOn with
    | tmul p y => exact diagonal_eq _ _ _ _ _ _ _
    | add _ _ hx hy => simp only [map_add,hx,hy]
  intro z hz
  change z ∈ diagonal (Poly V) (Poly W) a u at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,p,y,rfl⟩ := h
    exact Compact.difference (move Z d) g (p ⊗ₜ[Poly V] y)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    let L := r • (1 : Module.End ℂ (Pol ι ⊗[Poly V] M))
    exact Compact.maps_delta (f := L) (move_target Z d c r) hx

end BMSZ.AC.Commutative
