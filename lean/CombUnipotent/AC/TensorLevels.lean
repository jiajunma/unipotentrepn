import CombUnipotent.AC.NaturalShift
import CombUnipotent.AC.Full

/-! # Weighted levels and delayed symbols on the polynomial tensor product -/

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
  (F : Layers V X) (hf : ∀ x, ∃ n, x ∈ F.space n)

open Filtered.Natural

namespace Model

/-- The target trace operators on the tensor product itself, before
compact coinvariants or the Lie relations. -/
def tensorRaising : Fock.Raising F (TensorProduct.mk ℂ (Pol ι) X) W where
  moment := of_pullback β α Z.tgt
  act v := (Z.omegaLeft (HC.direction P v)).rTensor X
  top v d p m x := by
    obtain ⟨E,hE⟩ := Oscillator.target Z.chart Z.onto Z.tgt v
      (Z.oscillator.derived_covariance Z.chart.dual Z.onto (traceDirection P v).prop.1 Q.g.zero_mem)
    change (Z.oscillator.derived Z.chart.dual (traceDirection P v).val 0).rTensor X
        (p.val ⊗ₜ[ℂ] x.val) - (MvPolynomial.X (R := ℂ) v • p.val) ⊗ₜ[ℂ] x.val ∈ _
    rw [LinearMap.rTensor_tmul,hE,Tail.op_apply,TensorProduct.add_tmul,Algebra.smul_def]
    change (creation v * p.val) ⊗ₜ[ℂ] x.val + _ - (creation v * p.val) ⊗ₜ[ℂ] x.val ∈ _
    rw [add_sub_cancel_left]
    apply Fock.mem F (TensorProduct.mk ℂ (Pol ι) X) _ x
    have := E.degree d p
    omega

include hf in
theorem tensor_exhaustive (z : Pol ι ⊗[ℂ] X) :
    ∃ n, z ∈ (Z.tensorRaising F).layers.space n := by
  apply Fock.exhaustive F (TensorProduct.mk ℂ (Pol ι) X) _ z
  refine eq_top_iff.mpr fun y hy ↦ ?_
  clear hy
  induction y using TensorProduct.inductionOn with
  | tmul p x =>
    obtain ⟨m,hx⟩ := hf x
    exact Submodule.subset_span ⟨p,m,⟨x,hx⟩,rfl⟩
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

def tensorLevels (h : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ) :=
  (levels (Z.tensorRaising F).layers (Z.tensor_exhaustive F h)).delay j

theorem tensor_piece (j i : ℤ) :
    (Z.tensorLevels F hf j).piece i =
      level F (TensorProduct.mk ℂ (Pol ι) X) (i-j).toNat := rfl

theorem tensor_terms {d m : ℕ} (p : Slot ι d) (x : F.space m) (j : ℤ) :
    p.val ⊗ₜ[ℂ] x.val ∈ (Z.tensorLevels F hf j).piece ((d/2+m : ℕ)+j) := by
  rw [tensor_piece,add_sub_cancel_right,Int.toNat_natCast]
  exact Fock.slot_mem F _ p x le_rfl

def tensorSymbols (h : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ) :
    (Z.tensorLevels F h j).Gr ≃ₗ[ℂ] (Z.tensorRaising F).layers.Gr :=
  symbols _ _ _

theorem tensor_symbol (n : ℕ) (x : (Z.tensorRaising F).layers.space n) (j : ℤ) :
    ∃ z : (Z.tensorLevels F hf j).rees,
      (∀ i, z.val i = if i = (n : ℤ)+j then x.val else 0) ∧
      Z.tensorSymbols F hf j ((Z.tensorLevels F hf j).symbol z) =
        (Z.tensorRaising F).layers.term n x :=
  Filtered.Natural.pure _ _ _ _ _

end Model

end BMSZ.AC
