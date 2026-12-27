import CombUnipotent.Unitary.Whittaker

/-! # A positive continuous form on the compact picture of smooth induction -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

variable {G H : Type} [Group G] [Group H] {K : Type*} [TopologicalSpace K]
  {X : Action H} {Y : Action G}

/-- Restriction of smooth sections to compact coordinates. Joint continuity
is with respect to the given topology of the representation space. -/
structure Restriction (K : Type*) [TopologicalSpace K] (X : Action H) (Y : Action G) where
  eval : K → Y.V →ₗ[ℂ] X.V
  joint : Continuous (fun p : Y.V × K ↦ eval p.2 p.1)
  separates : ∀ x : Y.V, (∀ k, eval k x = 0) → x = 0

namespace Restriction

variable (R : Restriction K X Y) (Q : Hermitian X.V)
  (hc : Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2))

def coefficient (x y : Y.V) (k : K) := Q.B (R.eval k x) (R.eval k y)

include hc in
theorem continuous_coefficient (x y : Y.V) : Continuous (R.coefficient Q x y) :=
  hc.comp ((R.joint.comp (continuous_const.prodMk continuous_id)).prodMk
    (R.joint.comp (continuous_const.prodMk continuous_id)))

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (dk : Measure K) [IsFiniteMeasureOnCompacts dk]

include hc in
theorem integrable (x y : Y.V) : Integrable (R.coefficient Q x y) dk :=
  (R.continuous_coefficient Q hc x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The integral is linear in the first variable, as in the packet convention. -/
def form : Hermitian Y.V where
  B x y := ∫ k, R.coefficient Q x y k ∂dk
  add x y z := by
    have hd (k : K) : R.coefficient Q (x+y) z k =
        R.coefficient Q x z k + R.coefficient Q y z k := by
      rw [coefficient,coefficient,coefficient,map_add,Q.add]
    simp only [hd]
    exact integral_add (R.integrable Q hc dk x z) (R.integrable Q hc dk y z)
  smul a x y := by
    simp only [coefficient,map_smul,Q.smul,integral_const_mul]
  herm x y := by
    rw [← integral_conj]
    simp only [coefficient,Q.herm]

theorem form_apply (x y : Y.V) :
    (R.form Q hc dk).B x y = ∫ k, R.coefficient Q x y k ∂dk := rfl

theorem continuous_form : Continuous (fun p : Y.V × Y.V ↦ (R.form Q hc dk).B p.1 p.2) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support
    (f := fun p : Y.V × Y.V ↦ R.coefficient Q p.1 p.2) (isCompact_univ (X := K))
  · exact (hc.comp ((R.joint.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd)).prodMk (R.joint.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))).continuousOn
  · intro _ k _ hk
    exact (hk (Set.mem_univ k)).elim

theorem value (x : Y.V) :
    (R.form Q hc dk).val x = ∫ k, Q.val (R.eval k x) ∂dk :=
  (integral_re (R.integrable Q hc dk x x)).symm

theorem definite [dk.IsOpenPosMeasure] (hp : Q.Definite 1 ⊤) :
    (R.form Q hc dk).Definite 1 ⊤ := by
  intro x _ hx
  rw [one_mul,R.value]
  obtain ⟨k,hk⟩ := not_forall.mp (fun h ↦ hx (R.separates x h))
  apply (R.continuous_coefficient Q hc x x).re.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) _ (x := k)
  · exact (show 0 < Q.val (R.eval k x) by simpa using hp _ Submodule.mem_top hk).ne'
  · intro u
    simpa [coefficient,Hermitian.val] using
      hp.nonneg (x := R.eval u x) (Submodule.mem_top)

end Restriction

end BMSZ.Theory.InducedUnitary
