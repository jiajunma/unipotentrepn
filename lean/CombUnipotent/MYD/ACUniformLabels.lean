import CombUnipotent.MYD.ACInjection
import CombUnipotent.MYD.ACCollisionIff
import CombUnipotent.MYD.FixedFormCount

/-! # A uniform injectivity criterion for good-parity labels in all six types

Ordinary labels determine a marked integral cycle. Quaternionic labels
determine an unmarked signed cycle. Neither codomain stores the signature.
-/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting Quaternionic
variable {xs : DualPart} {s : Kind} {z z' : Signs}

/-- The two cycle models, retaining the marks in ordinary types. -/
abbrev CycleValue := ILS.MarkedCycle ⊕ SYD.Cycle

/-- Row criterion in ordinary types. Quaternionic types need no row test. -/
def CycleCriterion (xs : DualPart) (s : Kind) : Prop :=
  quaternionic s = true ∨ ACGap xs (root s)

theorem cycleCriterion_iff_rows (h : OrbitInput xs (root s)) :
    CycleCriterion xs s ↔ quaternionic s = true ∨
      ∀ j, row xs (acStart (root s) j) = row xs (acStart (root s) j + 3) →
        row xs (acStart (root s) j) = 0 := by
  rw [CycleCriterion,acGap_iff_rows h]

/-- Evaluation of a label in the cycle model for its type. -/
noncomputable def labelCycle (h : OrbitInput xs (root s)) (z : Signs)
    (t : Labels xs s z) : CycleValue :=
  if hq : quaternionic s = true then .inr (starEquiv h hq z t).val
  else .inl (ordinaryCycle h (Bool.eq_false_iff.mpr hq) z t)

theorem labelCycle_ordinary (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (t : Labels xs s z) :
    labelCycle h z t = .inl (ordinaryCycle h hr z t) := by
  rw [labelCycle,dite_eq_right (by simp [hr])]

theorem labelCycle_star (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (z : Signs) (t : Labels xs s z) :
    labelCycle h z t = .inr (starEquiv h hq z t).val := by
  rw [labelCycle,dite_eq_left hq]

theorem starFibre_signature {L : SYD.Cycle} (hl : L ∈ Fibre s xs z)
    (hr : L ∈ Fibre s xs z') : z = z' := by
  obtain ⟨E,_,_,hs,rfl⟩ := hl
  obtain ⟨F,_,_,hs',he⟩ := hr
  exact hs.symm.trans (((SYD.fc_sig_congr (basis_iff.mp he)).2).symm.trans hs')

/-- The real form can be read off a nonzero cycle in either model. -/
theorem labelCycle_signature (h : OrbitInput xs (root s)) {t : Labels xs s z}
    {u : Labels xs s z'} (he : labelCycle h z t = labelCycle h z' u) : z = z' := by
  cases hq : quaternionic s
  · rw [labelCycle_ordinary h hq,labelCycle_ordinary h hq,Sum.inl.injEq] at he
    have ht := simple h hq t
    rw [he] at ht
    exact ht.signature (simple h hq u)
  · rw [labelCycle_star h hq,labelCycle_star h hq,Sum.inr.injEq] at he
    have ht := (starEquiv h hq z t).prop
    rw [he] at ht
    exact starFibre_signature ht (starEquiv h hq z' u).prop

/-- Labels have admissible ordered signatures before using any packet input. -/
theorem form_of_label (h : OrbitInput xs (root s)) (t : Labels xs s z) : Form xs s z := by
  cases hq : quaternionic s
  · have hu := simple h hq t
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hu.1
    obtain ⟨E,hd,hz,_⟩ := (hu.2.2 x hx).2
    exact diagramFibre_form h hq ⟨_,E,hd,hz,rfl⟩
  · obtain ⟨E,ht,he,hz,_⟩ := (starEquiv h hq z t).prop
    have hb := bvCols_spec h
    rw [← hz]
    exact ⟨(SYD.sig_total _).trans ((he.size hb.sorted).trans hb.dimension),ht.signature⟩

theorem labelCycle_injective_iff (h : OrbitInput xs (root s)) :
    (∀ z, Function.Injective (labelCycle h z)) ↔ CycleCriterion xs s := by
  cases hq : quaternionic s
  · rw [CycleCriterion,or_iff_right (by simp [hq]),← ordinaryCycle_injective_iff h hq]
    simp only [Function.Injective,labelCycle_ordinary h hq,Sum.inl.injEq]
  · refine ⟨fun _ ↦ Or.inl hq,fun _ z t u he ↦ ?_⟩
    rw [labelCycle_star h hq,labelCycle_star h hq,Sum.inr.injEq] at he
    exact (starEquiv h hq z).injective (Subtype.ext he)

/-- Ordered signatures that are real forms of the given rank. -/
abbrev FormIndex (xs : DualPart) (s : Kind) := {z : Signs // Form xs s z}

theorem labelCycle_forms_iff (h : OrbitInput xs (root s)) :
    (∀ z : FormIndex xs s, Function.Injective (labelCycle h z.val)) ↔ CycleCriterion xs s := by
  rw [← labelCycle_injective_iff h]
  exact ⟨fun hi z t _ he ↦ hi ⟨z,form_of_label h t⟩ he,fun hi z ↦ hi z.val⟩

noncomputable def allLabelCycles (h : OrbitInput xs (root s)) (t : Σ z, Labels xs s z) :
    CycleValue := labelCycle h t.1 t.2

/-- The criterion characterizes injection on the full disjoint union.
Equality of outputs includes no separate equality of signatures. -/
theorem allLabelCycles_injective_iff (h : OrbitInput xs (root s)) :
    Function.Injective (allLabelCycles h) ↔ CycleCriterion xs s := by
  rw [← labelCycle_injective_iff h]
  constructor
  · intro hi z t u he
    exact sigma_mk_injective (hi (a₁ := ⟨z,t⟩) (a₂ := ⟨z,u⟩) he)
  · rintro hi ⟨z,t⟩ ⟨z',u⟩ he
    change labelCycle h z t = labelCycle h z' u at he
    obtain rfl := labelCycle_signature h he
    exact congrArg (Sigma.mk z) (hi z he)

end BMSZ.Construction
