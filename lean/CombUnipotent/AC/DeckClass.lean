import CombUnipotent.AC.Central
import CombUnipotent.AC.MixedClass

/-! # The anti-invariant summand and its zero geometric image -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}

variable {g : G}

omit [FiniteDimensional ℂ V] in
theorem deck_neg (d : Compatible s v) (hg : s.rep g = 1) (h2 : g*g = 1)
    (x : M) (hx : x ∈ opposite d g) : d.twist g x = -x := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨y,rfl⟩ := hx
    have h : d.twist g (d.twist g y) = y := by
      change (d.twist g * d.twist g) y = _
      rw [← map_mul,h2,map_one]
      rfl
    rw [map_sub,h,neg_sub]
  | zero => rw [map_zero,neg_zero]
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,neg_add]
  | smul p x _ hx =>
    have e : conjugate (1 : V ≃ₗ[ℂ] V) = id := by
      funext u
      apply LinearMap.ext
      intro y
      rfl
    rw [d.twist_semi,map_inv,hg,inv_one,e,MvPolynomial.rename_id,hx,smul_neg]
    rfl

variable [Module.Finite (Poly V) M]

/-- Check the deck action on the generator in the actual basis used
in the stabilizer presentation. -/
theorem generator_neg (d : Compatible s v) (hr : Rational s (compactOp d))
    (i : (orbitRanks Q ys).points) (u : Joint.At s i)
    (h : ∀ x, d.twist u.val x = -x) (x : (Joint.generator d hr i).space) :
    s.vacuum u.val • (Joint.generator d hr i).action u x = -x := by
  have := finite_fibre M ((orbitRanks Q ys).matrix i)
  let e := Stabilizer.coords (Fibre M ((orbitRanks Q ys).matrix i))
  let U := multiple M (point ((orbitRanks Q ys).matrix i)).asIdeal
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := U.mkQ_surjective z
  change s.vacuum u.val • e (Stabilizer.representation d i u (e.symm (e (U.mkQ y)))) = -e (U.mkQ y)
  rw [e.symm_apply_apply,← map_smul,← map_neg]
  apply congrArg e
  change s.vacuum u.val • U.mkQ (v u.val y) = -U.mkQ y
  rw [← LinearMap.map_smul_of_tower,← d.twist_apply,h,map_neg]

theorem negative_zero (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (hL : OnGenerators L)
    (d : Compatible s v) (hr : Rational s (compactOp d)) (hg : s.rep g = 1)
    (h : ∀ x, d.twist g x = -x) :
    L (reducedClass d (DualPart.momentDescent xs (finrank ℂ V))) = 0 := by
  rw [Joint.reduced_eq d hr,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let u : Joint.At s i := ⟨g,Joint.mem_at (by rw [hg]; rfl)⟩
  exact Joint.opposite_zero hs ht c (Joint.generator d hr i) u hg (generator_neg d hr i u h) hL

end BMSZ.AC.Commutative
