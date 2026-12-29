import CombUnipotent.AC.TensorEquivalence
import CombUnipotent.AC.TensorLevels

/-! # The diagonal source trace action on the filtered polynomial tensor product -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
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
  (F : Layers V X)

open TensorSymbol Filtered.Natural

namespace Model

/-- The diagonal action before imposing any relations. -/
def tensorSource (u : Coordinate V) : End ℂ (Pol ι ⊗[ℂ] X) :=
  (Z.omega (HC.direction Q u)).rTensor X + (F.act u).lTensor (Pol ι)

theorem tensorSource_apply (M : HC s X)
    (h : ∀ u, F.act u = M.D (HC.direction Q u))
    (u : Coordinate V) (p : Pol ι) (x : X) :
    Z.tensorSource F u (p ⊗ₜ[ℂ] x) =
      Z.omega (HC.direction Q u) p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D (HC.direction Q u) x := by
  rw [tensorSource,h u]
  rfl

/-- The oscillator has the negative source moment as its leading
coefficient. Its other summands already lie in the old layer. -/
theorem tensorSource_top (u : Coordinate V) {d m : ℕ}
    (p : Slot ι d) (x : F.space m) :
    Z.tensorSource F u (p.val ⊗ₜ[ℂ] x.val) -
      (p.val ⊗ₜ[ℂ] F.act u x.val - (MvPolynomial.X (R := ℂ) u • p.val) ⊗ₜ[ℂ] x.val) ∈
      (Z.tensorRaising F).layers.space (d/2+m) := by
  obtain ⟨E,hE⟩ := Oscillator.source Z.chart Z.onto Z.src u
    (Z.oscillator.derived_covariance Z.chart.dual Z.onto P.g.zero_mem (traceDirection Q u).prop.1)
  change (Z.oscillator.derived Z.chart.dual 0 (traceDirection Q u).val p.val) ⊗ₜ[ℂ] x.val +
    p.val ⊗ₜ[ℂ] F.act u x.val - _ ∈ _
  rw [hE,Tail.op_apply,neg_mul,TensorProduct.add_tmul,TensorProduct.neg_tmul,Algebra.smul_def]
  change -((creation u * p.val) ⊗ₜ[ℂ] x.val) + E.apply p.val ⊗ₜ[ℂ] x.val +
    p.val ⊗ₜ[ℂ] F.act u x.val - (p.val ⊗ₜ[ℂ] F.act u x.val - (creation u * p.val) ⊗ₜ[ℂ] x.val) ∈ _
  rw [show ∀ a b c : Pol ι ⊗[ℂ] X, -a + b + c - (c-a) = b by intros; abel]
  apply Fock.mem F (TensorProduct.mk ℂ (Pol ι) X) _ x
  have := E.degree d p
  omega

theorem tensorSource_shift (u : Coordinate V) :
    Symbols.Shift (Z.tensorRaising F).layers (Z.tensorRaising F).layers 1 (Z.tensorSource F u) := by
  intro n z hz
  change z ∈ level F (TensorProduct.mk ℂ (Pol ι) X) n at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d,m,p,x,hm,rfl⟩ := hz
    have ht := (Z.tensorRaising F).layers.mono (show d/2+m ≤ 1+n by omega)
      (Z.tensorSource_top F u p x)
    refine (Submodule.sub_mem_iff_left _ (Submodule.sub_mem _ ?_ ?_)).mp ht
    · exact Fock.slot_mem F (TensorProduct.mk ℂ (Pol ι) X) p
        (show F.space (m+1) from ⟨_,F.step u m _ x.prop⟩) (by omega)
    exact Fock.slot_mem F (TensorProduct.mk ℂ (Pol ι) X)
      (raiseSlot (of_pullback α β Z.src) u p) x (by omega)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Model

end BMSZ.AC
