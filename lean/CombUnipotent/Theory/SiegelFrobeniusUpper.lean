import CombUnipotent.Theory.SiegelFrobeniusAction

/-! # The vacuum lines and actual irreducible representations on the source -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  (F : Family A U R s xs q) (i : Cases s xs)

/-- The ambient vacuum character, with precisely the twist of the given row. -/
def weight : R.native.K →* ℂ where
  toFun a := (F.χ i).val a.val * SiegelSeed.vacuum (F.d i) a.val
  map_one' := by rw [Subgroup.coe_one,map_one,SiegelSeed.vacuum_one,one_mul]
  map_mul' a b := by
    rw [Subgroup.coe_mul,map_mul,SiegelSeed.vacuum_left _ a.prop]
    ring

theorem regular : Continuous (weight F i) :=
  ((F.χ i).cont.mul (SiegelSeed.vacuum_continuous _)).comp continuous_subtypeVal

theorem weight_norm (a : R.native.K) : ‖weight F i a‖ = 1 :=
  (norm_mul ..).trans (by rw [(F.χ i).unit,SiegelSeed.vacuum_unit _ a.prop,one_mul])

theorem vector (a : R.native.K) :
    F.action i a.val (SiegelRankOne.vector F i) =
      weight F i a • SiegelRankOne.vector F i := by
  have hw := (Fock.vacuum_line (F.d i).D₀ (h := a.val) (g := 1) a.prop
    (Kernel.compact _).one_mem).1
  change (F.χ i).val a.val • trivialFull (F.d i).ambient a.val (SiegelRankOne.vector F i) = _
  rw [SiegelRankOne.vector,SiegelVacuum.vector_eq,trivialFull,residual_mk]
  change (F.χ i).val a.val • (relations (Symplectic.source (F.d i).ambient)).mkQ
    (((F.d i).ambient.atPoint (a.val,1)).op (Vacuum.vector (F.n i))) = _
  rw [hw,map_smul,smul_smul]
  rfl

theorem simple : Positive.Irreducible (fun g ↦ (F.action i g).toLinearMap) := by
  intro S hc hs
  apply F.simple i S hc
  intro g v hv
  have hn := SiegelFourier.nonzero (F.χ i).val g
  have hu : (F.χ i).val g • trivialFull (F.d i).ambient g v ∈ S := hs g v hv
  simpa only [inv_smul_smul₀ hn] using S.smul_mem ((F.χ i).val g)⁻¹ hu

theorem continuous_action (x : F.space i) : Continuous (fun g ↦ F.action i g x) := by
  obtain ⟨w,rfl⟩ := (relations (Symplectic.source (F.d i).ambient)).mkQ_surjective x
  have h (g : R.G) : F.action i g ((relations (Symplectic.source (F.d i).ambient)).mkQ w) =
      proj (Symplectic.source (F.d i).ambient) (twisted (F.d i) (F.χ i) g w) := by
    change (F.χ i).val g • trivialFull (F.d i).ambient g
      ((relations (Symplectic.source (F.d i).ambient)).mkQ w) = _
    rw [trivialFull,residual_mk,← map_smul]
    rfl
  simp_rw [h]
  exact (proj _).continuous.comp (strong _ _ _)

end BMSZ.Theory.SiegelFrobenius
