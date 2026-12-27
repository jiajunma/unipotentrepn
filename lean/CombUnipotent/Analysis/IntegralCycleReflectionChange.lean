import CombUnipotent.Analysis.IntegralCycleReflectionTransport
import CombUnipotent.Analysis.IntegralCycleCharacter

/-! # Changing the vacuum between the two geometric lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD
open scoped Classical Fibres

universe u
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s t : PolarOrbit.Cover G C}
  {η : G →* ℂ} {b : Kind} {xs : DualPart} {O : OrbitRanks V xs}
  {K : Type*} {ρ : K → G} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v} {e : Polarized.Compatible t v}
  (h : s.rep = t.rep)

omit [IsScalarTower ℂ (Poly V) M] in
include h in
theorem change_compatible (d : Polarized.Compatible s v) : Polarized.Compatible t v :=
  ⟨d.one,d.mul,d.linear,fun g f m ↦ by rw [← h]; exact d.semi g f m⟩

include h in
theorem change_covers (u : Covers s ρ) : Covers t ρ := by
  unfold Covers
  rw [← h]
  exact u

include h in
theorem change_admissible {x : Module.End ℂ V}
    (d : Polarized.Compatible s v) (e : Polarized.Compatible t v)
    (hd : FibreAdmissible d x) : FibreAdmissible e x := by
  cases s
  cases t
  cases h
  intro p hp k hk m φ
  exact hd p hp k ⟨hk.origin,hk.central,hk.velocity⟩ m φ

variable [FiniteDimensional ℂ V]
open Characters MvPolynomial

theorem grade_inv (s : PolarOrbit.Cover G C) (g : G) :
    gradeDet C (s.rep g⁻¹) 1 = (gradeDet C (s.rep g) 1)⁻¹ := by
  have e (i : G) : Characters.character s 1 0 i = gradeDet C (s.rep i) 1 := by
    change gradeDet C (s.rep i) 1 ^ (1:ℕ) * gradeDet C (s.rep i) (-1) ^ (0:ℕ) = _
    rw [pow_one,pow_zero,mul_one]
  rw [← e,← e]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,inv_mul_cancel,map_one]

theorem grade_zpow (s : PolarOrbit.Cover G C) (m : ℤ) :
    ∃ f : Poly V, ∀ g, ev (s.rep g).toLinearMap f = gradeDet C (s.rep g) 1 ^ m := by
  obtain ⟨p,hp⟩ := grade_polynomial C 1
  cases m with
  | ofNat n =>
    refine ⟨p ^ n,fun g ↦ ?_⟩
    rw [map_pow,hp _ (s.compact g),Int.ofNat_eq_natCast,zpow_natCast]
  | negSucc n =>
    let p' := rename (fun l : Coordinate V ↦ l.comp (C.bilAdjoint C)) p
    refine ⟨p' ^ (n+1),fun g ↦ ?_⟩
    have he : ev (s.rep g).toLinearMap p' = ev (s.rep g⁻¹).toLinearMap p := by
      unfold p'
      rw [Regular.inv_rep,ev,eval_rename]
      rfl
    rw [map_pow,he,hp _ (s.compact g⁻¹),grade_inv,Int.negSucc_eq,zpow_neg,← Nat.cast_succ,
      zpow_natCast,inv_pow]

include h in
theorem vacuum_ratio (hs : Correction s η) (ht : Correction t η) :
    ∃ f : Poly V, ∀ g, ev (s.rep g).toLinearMap f * s.vacuum g = t.vacuum g := by
  obtain ⟨n,hn⟩ := hs
  obtain ⟨m,hm⟩ := ht
  obtain ⟨f,hf⟩ := grade_zpow s (m-n)
  refine ⟨f,fun g ↦ ?_⟩
  have h₀ : gradeDet C (s.rep g) 1 ≠ 0 := by
    have hu := char_nonzero (Characters.character s 1 0) g
    change gradeDet C (s.rep g) 1 ^ (1:ℕ) * gradeDet C (s.rep g) (-1) ^ (0:ℕ) ≠ 0 at hu
    rwa [pow_one,pow_zero,mul_one] at hu
  apply mul_right_cancel₀ (char_nonzero η g)
  rw [mul_assoc,hn,hm,hf,← h,← zpow_add₀ h₀,sub_add_cancel]

omit [IsScalarTower ℂ (Poly V) M] in
include h in
theorem change_algebraic (hs : Correction s η) (ht : Correction t η)
    (ha : d.Algebraic) (e : Polarized.Compatible t v) : e.Algebraic := by
  obtain ⟨f,hf⟩ := vacuum_ratio h hs ht
  intro m
  obtain ⟨F,hF,he⟩ := ha m
  have hp : Regular.Scalar (fun z ↦ eval z f) := ⟨f,fun _ ↦ rfl⟩
  refine ⟨_,Regular.Expression.smul hp hF,fun g ↦ ?_⟩
  change ev (t.rep g).toLinearMap f • F _ = t.vacuum g • v g m
  rw [← h,he,Compatible.twist_apply,← mul_smul,hf]

omit [FiniteDimensional ℂ V] in
def change_tests {x : Module.End ℂ V} (h : s.rep = t.rep)
    (T : RowTests t x) : RowTests s x where
  rows := T.rows
  active := T.active
  lift := T.lift
  probe j := by rw [h]; exact T.probe j
  square j := by rw [h]; exact T.square j
  commute i j := by rw [h]; exact T.commute i j

def change_index (h : s.rep = t.rep) (J : Indexed t O) : Indexed s O where
  ideal := J.ideal
  slice := J.slice
  base := J.base
  fits := J.fits
  signed := J.signed
  tests i := change_tests h (J.tests i)

omit [FiniteDimensional ℂ V] in
include h in
theorem change_term (J : Indexed t O) (d : Polarized.Compatible s v)
    (e : Polarized.Compatible t v) (i : O.points) :
    (change_index h J).term η d i = J.term η e i := by
  cases s
  cases t
  cases h
  rfl

variable (A : Indexed s O) (J : Indexed t O) (hr : Realizes C b)
  (hn : Normal s η) (hc : Correction s η) (hn' : Normal t η) (hc' : Correction t η)
  (ha : d.Algebraic)

include h hn hc hr ha in
theorem change_reduced [Module.Finite (Poly V) M] (e : Polarized.Compatible t v)
    (had : ∀ i : O.points, FibreAdmissible d (O.matrix i)) :
    (A.reduced hn).value d = (J.reduced hn').value e := by
  change (∑ i : O.points, A.term η d i) = ∑ i : O.points, J.term η e i
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨L⟩ := splitting hr (A.slice i) (O.column i i.prop).nilpotent hn hc ha (had i)
  rw [← change_term h J d e,L.source_term A i hr,L.source_term (change_index h J) i hr]

variable {K' : Type*} {σ : K' → G} (hρ : Covers s ρ) (hσ : Covers t σ)
  [IsNoetherian (Poly V) M] {r : ℕ} (hm : power M (output C xs) r = ⊥)

include h hc hc' hr ha hm in
theorem change_marked (e : Polarized.Compatible t v)
    (had : ∀ n < r, ∀ i : O.points, FibreAdmissible (d.layer (preserve d xs) n) (O.matrix i)) :
    ((A.reduced hn).associated hρ).value (v ∘ ρ) =
      ((J.reduced hn').associated hσ).value (v ∘ σ) := by
  let X := (((A.reduced hn).associated hρ).via ρ)
  let Y := (((J.reduced hn').associated hσ).via σ)
  have he := change_algebraic h hc hc' ha e
  have hx : X.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
  have hy : Y.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,e,he⟩
  have hp := preserve d xs
  change X.value v = Y.value v
  rw [Associated.powers hx hp r hm,Associated.powers hy hp r hm]
  apply Finset.sum_congr rfl
  intro n hh
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output C xs) n
  change ((A.reduced hn).associated hρ).value (hp.action n ∘ ρ) =
    ((J.reduced hn').associated hσ).value (hp.action n ∘ σ)
  rw [(A.reduced hn).thin hρ (ha.layer hp n) (Associated.valid_layer hx hp n) hz,
    (J.reduced hn').thin hσ (he.layer hp n) (Associated.valid_layer hy hp n) hz]
  exact change_reduced h A J hr hn hc hn' (ha.layer hp n) (e.layer hp n)
    (had n (Finset.mem_range.mp hh))

include h hc hc' hr ha hm in
theorem change_pair (e : Polarized.Compatible t v)
    {Y : (full s O).K} {w : MarkedCycle}
    (hy : (Y,w) ∈ paired s O b η) (hle : (associated A hρ).value (v ∘ ρ) ≤ Y)
    (hw : MultiplicityFree w) :
    let z := ((A.reduced hn).associated hρ).value (v ∘ ρ)
    e.Algebraic ∧ ((J.reduced hn').associated hσ).value (v ∘ σ) = z ∧
      ((associated J hσ).value (v ∘ σ),z) ∈ paired t O b η ∧ z ≤ w ∧ MultiplicityFree z := by
  obtain ⟨hp,hz,hl⟩ := below_pair A hr hc hn hρ ha hm hy hle (fun i ↦ hw.weak_le_one i)
  have he := change_algebraic h hc hc' ha e
  have heq := change_marked h A J hr hn hc hn' hc' ha hρ hσ hm e hl
  refine ⟨he,heq.symm,?_,hz,hw.of_le hz (fun i ↦ (paired_component hp i).1)⟩
  rw [heq]
  apply pair_associated J hn' hr hc' hσ he hm
  intro n hh i
  exact change_admissible h _ _ (hl n hh i)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
