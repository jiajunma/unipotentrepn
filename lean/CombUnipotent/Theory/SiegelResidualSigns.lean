import CombUnipotent.Theory.SiegelResidualRepresent

/-! # Opposite lower signatures and their actual compact characters -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

def reverse (r : Lower xs) : Lower xs := by
  have h := (lower_signatures (xs := xs) _).mp r.prop
  exact ⟨r.val.swap,(lower_signatures _).mpr
    ⟨(Nat.add_comm ..).trans h.1,h.2.2,h.2.1⟩⟩

theorem reverse_reverse (r : Lower xs) : reverse (reverse r) = r := rfl

variable (r : Lower xs)
abbrev row := trivialAction (Z.d r).ambient

def gamma : Z.space r :=
  (relations (Symplectic.source (Z.d r).ambient)).mkQ (Vacuum.vector (Z.n r))

def lower : R.native.K →* ℂ where
  toFun a := SiegelSeed.vacuum (Z.d r) a.val
  map_one' := SiegelSeed.vacuum_one _
  map_mul' a _ := SiegelSeed.vacuum_left _ a.prop _

theorem lower_cont : Continuous (lower Z r) :=
  (SiegelSeed.vacuum_continuous _).comp continuous_subtypeVal

theorem lower_unit (a : R.native.K) : ‖lower Z r a‖ = 1 :=
  SiegelSeed.vacuum_unit _ a.prop

theorem lower_vector (a : R.native.K) :
    row Z r a.val (gamma Z r) = lower Z r a • gamma Z r := by
  have hw := (Fock.vacuum_line (Z.d r).D₀ (h := a.val) (g := 1) a.prop
    (Kernel.compact _).one_mem).1
  change trivialFull (Z.d r).ambient a.val (gamma Z r) = _
  rw [gamma,trivialFull,residual_mk]
  change (relations (Symplectic.source (Z.d r).ambient)).mkQ
    (((Z.d r).ambient.atPoint (a.val,1)).op (Vacuum.vector (Z.n r))) = _
  rw [hw,map_smul]
  rfl

def SignsMatch : Prop := ∀ j, ((Z.H j).sig.p,(Z.H j).sig.q) = j.val

theorem lower_sign (h : SignsMatch Z) (ht : R.sig.kind = .Dstar) (a : R.native.K) :
    lower Z r a = SiegelRankOne.det R a ^ (-(((r.val.1 : ℤ) - r.val.2)/2)) := by
  have he : imbalance (Z.H r).sig = (r.val.1 : ℤ) - r.val.2 :=
    congrArg (fun z : Signs ↦ (z.1 : ℤ) - z.2) (h r)
  change SiegelSeed.vacuum (Z.d r) a.val = _
  rw [SiegelSeed.compact_value _ (Z.phase r) a.prop,he,ht,
    (Z.phase r).large.standard.line.det (.inr ht) _ a.prop]
  rfl

theorem opposite_sign (h : SignsMatch Z) (ht : R.sig.kind = .Dstar) (a : R.native.K) :
    lower Z (reverse r) a = (lower Z r a)⁻¹ := by
  rw [lower_sign Z _ h ht,lower_sign Z _ h ht,← zpow_neg]
  have he := ((lower_signatures (xs := xs) _).mp r.prop).2
  unfold bothEven at he
  apply congrArg (fun z : ℤ ↦ SiegelRankOne.det R a ^ z)
  simp only [reverse,Prod.fst_swap,Prod.snd_swap]
  omega

abbrev factor := P.series (first s)
abbrev chart := P.normalized (first s)
abbrev dual := reciprocal (P.ψ (first s))
abbrev Dual (L : Sections R) := ScalarSection P.chart (dual P) L

theorem dual_power (hc : s = .Cstar) (hs : Setup s xs q)
    (hv : ∃ v, v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (t : P.chart.frame.native.large) :
    P.chart.frame.native.char (dual P) t =
      ((‖SiegelCharacter.determinant P.chart.frame.native t‖ ^
        (((Z.H r).sig.dim : ℝ)/2) : ℝ) : ℂ) := by
  obtain ⟨_,hv⟩ := hv
  rw [dual,SiegelCharacter.quaternion_dual _ hs hv (P.natural _) (.inl hc)]
  have he : ((xs.sum : ℝ) - 4 * parameter s)/2 = ((Z.H r).sig.dim : ℝ)/2 := by
    rw [← Z.size r,congrArg parameter hc]
    norm_num [parameter]
  rw [he]

end BMSZ.Theory.SiegelResidual
