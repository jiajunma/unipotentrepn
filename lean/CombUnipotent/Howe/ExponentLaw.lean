import CombUnipotent.AC.ClassicalVacuum
import CombUnipotent.AC.Deck
import CombUnipotent.Analysis.CompactVacuumAmbient
import CombUnipotent.Howe.SheetAction

/-!
# Rationality is unchanged by a classical vacuum normalization

The same compact group occurs in two consecutive polynomial models.
Faithfulness forces every metaplectic exponent to be odd, including
on the group over dimension zero. The quotient of two allowed vacua
is therefore a polynomial in the matrix entries.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.Symplectic Analysis.SectionTen.Moment
open Cycle Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {k : Kind} {m n : ℤ}

theorem ClassicalCover.odd_exponent (hs : ClassicalCover (cover Q .M n)) : n % 2 = 1 := by
  by_contra h
  have e := Two.Fock.even_minus_one n (by omega)
  apply deck_nontrivial Q
  apply hs.faithful
  refine Prod.ext ?_ ?_
  · change (cover Q .M n).rep (deck Q) = (cover Q .M n).rep 1
    rw [map_one]
    rfl
  change (cover Q .M n).vacuum (deck Q) = (cover Q .M n).vacuum 1
  rw [map_one,deck_power,e]

theorem ClassicalCover.vacuum_correction (hs : ClassicalCover (cover Q k n)) :
    Correction (cover Q k n) (root Q k) := by
  by_cases hk : k = .M
  · subst k
    obtain ⟨a,ha⟩ : ∃ a : ℤ, n + 1 = 2 * a :=
      ⟨(n+1)/2,by have := hs.odd_exponent; omega⟩
    refine ⟨a,fun g ↦ ?_⟩
    change (cover Q .M n).vacuum g * root Q .M g = delta Q (projection Q .M g) ^ a
    rw [vacuum,line,ite_eq_left rfl,← SquareRoot.square Q .M rfl,← zpow_ofNat,← zpow_mul,
      ← ha,zpow_add_one₀ (char_nonzero (root Q .M) g)]
  refine ⟨n,fun g ↦ ?_⟩
  change (cover Q k n).vacuum g * root Q k g = delta Q (projection Q k g) ^ n
  rw [vacuum,line,ite_eq_right hk,SquareRoot.trivial Q k hk,MonoidHom.one_apply,mul_one]
  rfl

theorem Rational.change_exponent {r : group Q k → Module.End ℂ X}
    (hr : Rational (cover Q k m) r) (hs : ClassicalCover (cover Q k m))
    (ht : ClassicalCover (cover Q k n)) : Rational (cover Q k n) r := by
  obtain ⟨p,hp⟩ := vacuum_ratio (s := cover Q k m) (t := cover Q k n) rfl
    hs.vacuum_correction ht.vacuum_correction
  let s := cover Q k m
  have hf : MatrixMap s (fun g ↦ ev (s.rep g).toLinearMap p) :=
    Joint.polynomial_matrix p (fun _ ↦ rfl)
  intro x
  obtain ⟨A,B,hA,hB,he⟩ := hr x
  have ha : MatrixMap s (fun g ↦ A (Infinitesimal.point (s.rep g).toLinearMap)) :=
    ⟨A,hA,fun _ ↦ rfl⟩
  obtain ⟨C,hC,hc⟩ := hf.smul ha
  refine ⟨C,B,hC,hB,fun g ↦ ?_⟩
  let z := Infinitesimal.point (s.rep g).toLinearMap
  change (cover Q k n).vacuum g • r g x = C z + (cover Q k n).vacuum g • B z
  have eq := congrArg (ev (s.rep g).toLinearMap p • ·) (he g)
  change ev (s.rep g).toLinearMap p • ((cover Q k m).vacuum g • r g x) =
    ev (s.rep g).toLinearMap p • (A z + (cover Q k m).vacuum g • B z) at eq
  rw [smul_add,← mul_smul,← mul_smul] at eq
  rw [← hp,hc]
  exact eq

end BMSZ.AC
