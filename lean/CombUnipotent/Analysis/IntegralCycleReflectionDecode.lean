import CombUnipotent.Analysis.IntegralCycleReflectionPairing

/-!
# Recovering the full class from admissible marked data

On the pairs furnished by the orbit data in (9.16), order comparisons
and equalities of marked cycles imply the corresponding statements in
the full stabilizer Grothendieck group.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open scoped Classical Fibres

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {k : Kind} {η : G →* ℂ}
  (J : Indexed s O) (hr : Graded.Realizes C k) (hc : Correction s η)

abbrev Data (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) :=
  Σ i : O.points, Datum s (O.matrix i)

def encode (e : Data s O) : MarkedPoint :=
  Datum.label hr (J.slice e.1) (O.column e.1 e.1.prop).nilpotent hc e.2

theorem encode_orbit (e : Data s O) : forgetPoint (encode J hr hc e) = e.1.val := by
  obtain ⟨E,_,he,_,hl⟩ := Datum.spec hr (J.slice e.1)
    (O.column e.1 e.1.prop).nilpotent hc e.2
  rw [encode,← hl,forgetPoint_eq,orbit_of_fit J e.1 he]

theorem encode_injective : Function.Injective (encode J hr hc) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have he : i = j := Subtype.ext (((encode_orbit J hr hc ⟨i,e⟩).symm.trans
    (congrArg forgetPoint h)).trans (encode_orbit J hr hc ⟨j,f⟩))
  subst j
  have hf : e = f := Datum.injective hr (J.slice i) (O.column i i.prop).nilpotent hc h
  subst f
  rfl

def liftPoint : MarkedPoint → (full s O).K :=
  Function.extend (encode J hr hc) (fun e ↦ atom e.2) (fun _ ↦ 0)

theorem liftPoint_encode (e : Data s O) :
    liftPoint J hr hc (encode J hr hc e) = atom e.2 :=
  (encode_injective J hr hc).extend_apply _ _ e

theorem liftPoint_mem (x : MarkedPoint) : liftPoint J hr hc x ∈ admissibleCone s O := by
  by_cases h : ∃ e, encode J hr hc e = x
  · obtain ⟨e,rfl⟩ := h
    rw [liftPoint_encode]
    exact atom_mem e.2
  rw [liftPoint,Function.extend_apply' _ _ _ h]
  exact (admissibleCone s O).zero_mem

def decode : MarkedCycle →ₗ[ℤ] (full s O).K :=
  Finsupp.linearCombination ℤ (liftPoint J hr hc)

theorem decode_generator (i : O.points) (e : Datum s (O.matrix i)) {E : ILS}
    (hf : Fits C (O.matrix i) E) (ht : MYD.Typed k E)
    (R : Reading s (O.matrix i) E η e.action) : decode J hr hc (generator E) = atom e := by
  have he : E.marked = encode J hr hc ⟨i,e⟩ :=
    (Datum.independent hr (J.slice i) (O.column i i.prop).nilpotent hc e R hf ht).symm
  rw [decode,generator,Finsupp.linearCombination_single,one_smul,he,liftPoint_encode]

omit [FiniteDimensional ℂ V] in
theorem admissible_nonneg {y : (full s O).K} (h : y ∈ admissibleCone s O) : 0 ≤ y := by
  induction h using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨_,e,rfl⟩ := hy
    exact ofAction_nonneg (line_regular e)
  | zero => exact le_rfl
  | add _ _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem decode_mem {v : MarkedCycle} (h : 0 ≤ v) : decode J hr hc v ∈ admissibleCone s O := by
  rw [decode,Finsupp.linearCombination_apply,Finsupp.sum]
  refine (admissibleCone s O).sum_mem fun x _ ↦ ?_
  have hx := (admissibleCone s O).nsmul_mem (liftPoint_mem J hr hc x) (v x).toNat
  rwa [← natCast_zsmul,Int.toNat_of_nonneg (h x)] at hx

theorem decode_nonneg {v : MarkedCycle} (h : 0 ≤ v) : 0 ≤ decode J hr hc v :=
  admissible_nonneg (decode_mem J hr hc h)

theorem decode_monotone : Monotone (decode J hr hc) := by
  intro v w hv
  rw [← sub_nonneg,← map_sub]
  exact decode_nonneg J hr hc (sub_nonneg.mpr hv)

include J hr hc in
theorem paired_decode {p : (full s O).K × MarkedCycle} (hp : p ∈ paired s O k η) :
    decode J hr hc p.2 = p.1 := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,e,E,hf,ht,⟨R⟩,rfl⟩ := hx
    exact decode_generator J hr hc i e hf ht R
  | zero => exact map_zero _
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]

include J hr hc

theorem paired_le {p q : (full s O).K × MarkedCycle}
    (hp : p ∈ paired s O k η) (hq : q ∈ paired s O k η) (h : p.2 ≤ q.2) : p.1 ≤ q.1 := by
  rw [← paired_decode J hr hc hp,← paired_decode J hr hc hq]
  exact decode_monotone J hr hc h

theorem paired_eq {p q : (full s O).K × MarkedCycle}
    (hp : p ∈ paired s O k η) (hq : q ∈ paired s O k η) (h : p.2 = q.2) : p.1 = q.1 := by
  rw [← paired_decode J hr hc hp,← paired_decode J hr hc hq,h]

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
