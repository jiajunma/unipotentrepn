import CombUnipotent.Analysis.IntegralCycleParity

/-! # The determinant twist on the reduced marked cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}
open BMSZ.Orbit.MYD _root_.ILS
variable {x : Module.End ℂ V} {η : G →* ℂ} {E F : ILS}
  (T : RowTests s x)

open Characters _root_.ACResult

theorem action_twist (hx : x ∈ C.p) (hn : IsNilpotent x)
    (d : Compatible s u₁) (p q : ℕ) (i : T.rows) (y : Fibre M x) :
    action T η (multiplied d (character s p q)) i y =
      (-1:ℂ)^parity p q i • action T η d i y := by
  obtain ⟨z,rfl⟩ := (multiple M (point x).asIdeal).mkQ_surjective y
  rw [action_mk,action_mk]
  change (multiple M (point x).asIdeal).mkQ
    (η (T.lift i)⁻¹ • (character s p q (T.lift i) • u₁ (T.lift i) z)) = _
  rw [on_test T hx hn,smul_comm,map_smul_of_tower]

theorem space_twist (hx : x ∈ C.p) (hn : IsNilpotent x)
    (d : Compatible s u₁) (p q : ℕ) (ε : T.rows → Bool) :
    space (fun i ↦ action T η (multiplied d (character s p q)) i)
      Finset.univ (shift T p q ε) = space (fun i ↦ action T η d i) Finset.univ ε := by
  unfold space
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq,action_twist (η := η) T hx hn d p q]
  have he (i : T.rows) : bit (shift T p q ε i) = (-1:ℂ)^parity p q i * bit (ε i) :=
    alter_bit _ _
  simp only [he,mul_smul]
  constructor
  · intro h i hi
    exact (smul_right_injective _ (by simp : (-1:ℂ)^parity p q i ≠ 0)) (h i hi)
  intro h i hi
  rw [h i hi]

theorem signs_twist (hx : x ∈ C.p) (hn : IsNilpotent x) (hd : C.d = 1)
    (he : C.ε = 1) (hf : Fits C x E) (η : G →* ℂ) (d : Compatible s u₁) (p q : ℕ) :
    signs T E (fun i ↦ action T η (multiplied d (character s p q)) i) =
      linearTwist ((-1)^p) ((-1)^q) (signs T E (fun i ↦ action T η d i)) := by
  rw [signs,signs,map_sum]
  symm
  apply Fintype.sum_equiv (shift T p q)
  intro ε
  rw [space_twist T hx hn,map_nsmul,twist_generator,generator,generator,
    diagram_shift T hd he hf]

theorem Indexed.twist {O : OrbitRanks V xs} (J : Indexed s O) (hη : Normal s η)
    (hd : C.d = 1) (he : C.ε = 1) (d : Compatible s u₁) (p q : ℕ) :
    (J.reduced hη).value (multiplied d (character s p q)) =
    linearTwist ((-1)^p) ((-1)^q) ((J.reduced hη).value d) := by
  change ∑ i, J.term η (multiplied d (character s p q)) i =
    linearTwist ((-1)^p) ((-1)^q) (∑ i, J.term η d i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ signs_twist (J.tests i) (J.slice i)
    (O.column i i.prop).nilpotent hd he (J.fits i) η d p q

end BMSZ.Analysis.SectionTen.Moment.Cycle
