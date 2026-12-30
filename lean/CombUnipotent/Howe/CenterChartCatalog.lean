import CombUnipotent.Howe.CenterEvaluationTransport
import CombUnipotent.Howe.CenterSignatures
import CombUnipotent.Howe.CenterTower
import CombUnipotent.Theory.JAMSAdaptedExistence

/-!
# A standard full chart on the native cover at every admissible signature

Use the normalized bilinear form of the actual standard group.
Transport a single group's indexed center without changing any of
its spectral values. No identification of real group actions is needed.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.Howe.SmoothTower
open GoodCoinvariant GoodParameter GoodTower Orbit JAMS
open scoped Classical

theorem standard_basis (s : Signature) :
    Nonempty (Adaptation (standardGroup s).space (standardGroup s).sig.dim
      (family (standardGroup s).sig.kind)) := by
  rw [standardGroup_sig]
  obtain ⟨b,hb⟩ := JAMS.Family.adapted_exists s
  exact ⟨b,hb⟩

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs} {f : RealForm D M s z}

theorem realForm_signature (f : RealForm D M s z) (h : Parameter.Valid s z) :
    f.base.sig = (groupAt s z).sig := by
  rw [group_signature (valid_of_parameter h)]
  have hk := f.kind
  have hz := f.signs
  generalize f.base.sig = a at hk hz ⊢
  cases a
  change _ = s at hk
  subst s
  subst z
  rfl

def nativeIndex (f : RealForm D M s z) (h : Parameter.Valid s z)
    (e : f.R ≃ₐ[ℂ] algebraAt (cover s z)) : centerAt (cover s z) f.Z where
  incl := e ∘ f.center.incl
  value := f.center.value
  separates i j a := by
    apply congrArg e
    apply f.center.separates
    intro l hl
    rw [realForm_signature f h] at hl
    exact a l hl

theorem compare_native (h : Parameter.Valid s z)
    (u : AtGroup f) (hn : NormalizedChart u.harishChandra) :
    ∃ (e : f.R ≃ₐ[ℂ] algebraAt (cover s z))
      (c : (nativeModel (cover s z)).HarishChandra (nativeIndex f h e)), StandardCenter c := by
  obtain ⟨c,hc⟩ := StandardCenter.of_indexed hn (BMSZ.Howe.CenterIndex.indexed_center u hn)
  obtain ⟨e,y,H,hi,hv,a⟩ := StandardCenter.transport u.realization (nativeModel (cover s z))
    hc (realForm_signature f h) (standard_basis (signature s z))
  have eq : y = nativeIndex f h e := by
    cases y with
    | mk i value _ =>
      change i = e ∘ f.center.incl at hi
      change value = f.center.value at hv
      subst i value
      rfl
  subst y
  exact ⟨e,H,a⟩

variable (b : Catalog D M) (t : LieModels b)

include t in
theorem standard_from_catalog : StandardCharts := by
  intro s z h
  obtain ⟨e,c,hc⟩ := compare_native h (t s z h).toAtGroup (t s z h).normalized
  exact ⟨_,_,c,hc⟩

end BMSZ.Theory.Paper.Howe
