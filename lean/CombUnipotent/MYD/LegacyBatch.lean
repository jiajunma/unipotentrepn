import CombUnipotent.MYD.LegacyILS
import CombUnipotent.CountingProof.LegacyDictionaryList

/-!
# Sequential evaluation of the original associated-cycle routine

The cache is passed from each call to the next. The entries keep the historical
marking. Only the returned rows are relabelled for comparison with computeAll.
-/

noncomputable section

namespace BMSZ.Construction.LegacyILS

open DualPart
open DualPart.Counting.LegacyDictionary
open BMSZ.Counting.LegacyTwist (packed)

abbrev Request := PBP × PPSet
abbrev Row := PBP × PPSet × ACResult

/-- Every request is an extended parameter. A batch may mix labels and partitions. -/
def ValidRequests (xs : List Request) : Prop :=
  ∀ a ∈ xs, ∃ dp γ, a ∈ extended dp γ

/-- Empty paintings use their base lists without writing to the cache. -/
def Covers (d : Cache) (xs : List Request) : Prop :=
  ∀ a ∈ xs, a.1.depth ≠ 0 → d (key a.1 a.2) = some (a.1.oldCycle a.2)

/-- The expected historical row before any change of marking. -/
def historical (a : Request) : Row := (a.1, a.2, a.1.oldCycle a.2)

/-- Apply the change of marking to the returned list, retaining the input and its label. -/
def correct (a : Row) : PBP × PPSet × Option ACResult :=
  (a.1, a.2.1, some (a.2.2.relabel a.1.γ))

/-- Calls run in list order, stopping on a failed check. -/
def batch : List Request → Cache → Option (List Row × Cache)
  | [], c => some ([], c)
  | (τ, w) :: xs, c => do
    let (L, d) ← compute τ (normalize w) c
    let (ys, e) ← batch xs d
    return ((τ, w, L) :: ys, e)

variable {dp : DualPart} {γ : RootType} {xs : List Request} {c : Cache}

theorem valid_of_perm (hp : xs.Perm (extended dp γ)) : ValidRequests xs :=
  fun _ ha ↦ ⟨dp, γ, hp.mem_iff.mp ha⟩

/-- Soundness and all cache entries survive the entire sequence, even with repeated keys. -/
theorem batch_run (hx : ValidRequests xs) (hc : Sound c) :
    ∃ d, batch xs c = some (xs.map historical, d) ∧ Sound d ∧ Extends c d ∧ Covers d xs := by
  induction xs generalizing c with
  | nil => exact ⟨c, rfl, hc, fun _ _ h ↦ h, by simp [Covers]⟩
  | cons a xs ih =>
    rcases a with ⟨τ,w⟩
    obtain ⟨dp,γ,ht⟩ := hx (τ,w) List.mem_cons_self
    obtain ⟨d,hd,hs,he,hk⟩ := run_eq ht hc
    have hcall : compute τ (normalize w) c = some (τ.oldCycle w, d) := by
      rw [compute, normalize_get, hd]
    obtain ⟨e,heq,hse,hee,hcover⟩ :=
      ih (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha)) hs
    refine ⟨e, ?_, hse, fun k L h ↦ hee k L (he k L h), ?_⟩
    · rw [batch, hcall]
      simp only [Option.bind_eq_bind, Option.bind_some, heq]
      rfl
    · intro a ha hn
      rcases List.mem_cons.mp ha with rfl | h
      · exact hee _ _ (hk hn)
      · exact hcover a h hn

/-- On a second pass the nonempty requests hit and the base cases perform no writes. -/
theorem batch_replay (hx : ValidRequests xs) (hk : Covers c xs) :
    batch xs c = some (xs.map historical, c) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨τ,w⟩
    obtain ⟨dp,γ,ht⟩ := hx (τ,w) List.mem_cons_self
    have hcall : compute τ (normalize w) c = some (τ.oldCycle w, c) := by
      by_cases hn : τ.depth = 0
      · rw [base hn, LegacyAC.old_base hn]
      · exact hit ht hn (hk _ List.mem_cons_self hn)
    have heq := ih (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha))
      (fun a ha ↦ hk a (List.mem_cons_of_mem _ ha))
    rw [batch, hcall]
    simp only [Option.bind_eq_bind, Option.bind_some, heq]
    rfl

theorem corrected_all (dp : DualPart) (γ : RootType) :
    ((extended dp γ).map historical).map correct = computeAll dp γ := by
  simp only [computeAll, List.map_map, Function.comp_def, historical, correct,
    PBP.computeAC_eq, PBP.cycle_from_old]

/-- In canonical order even the sequence of inputs, coefficients and split terms agrees. -/
theorem batch_all (dp : DualPart) (γ : RootType) (hc : Sound c) :
    ∃ ys d, batch (extended dp γ) c = some (ys, d) ∧ ys.map correct = computeAll dp γ ∧
      Sound d ∧ Extends c d ∧ Covers d (extended dp γ) := by
  obtain ⟨d,hd,hs,he,hk⟩ := batch_run (valid_of_perm (List.Perm.refl (extended dp γ))) hc
  exact ⟨_, d, hd, corrected_all dp γ, hs, he, hk⟩

theorem batch_empty (dp : DualPart) (γ : RootType) :
    ∃ ys d, batch (extended dp γ) empty = some (ys, d) ∧ ys.map correct = computeAll dp γ ∧
      Sound d ∧ Extends empty d ∧ Covers d (extended dp γ) :=
  batch_all dp γ sound_empty

/-- Input permutations permute whole rows while preserving the order within each cycle. -/
theorem batch_perm (hp : xs.Perm (extended dp γ)) (hc : Sound c) :
    ∃ d, batch xs c = some (xs.map historical, d) ∧
      ((xs.map historical).map correct).Perm (computeAll dp γ) ∧
      Sound d ∧ Extends c d ∧ Covers d (extended dp γ) := by
  obtain ⟨d,hd,hs,he,hk⟩ := batch_run (valid_of_perm hp) hc
  refine ⟨d, hd, ?_, hs, he, fun a ha ↦ hk a (hp.mem_iff.mpr ha)⟩
  rw [← corrected_all]
  exact (hp.map historical).map correct

/-- Dictionary values in the iteration order of the selected-shape filling loops,
with the fixed exterior label retained in the painting. -/
def graphInputs (h : OrbitInput dp γ) : List Request :=
  (inputs h).map fun a ↦ ((bijection h a).1.val, (bijection h a).2.val)

def packRequest (a : Request) : DRC × PPSet := (packed a.1, a.2)

theorem graphInputs_eq (h : OrbitInput dp γ) :
    (graphInputs h).map packRequest = (graph h).map Prod.snd := by
  rw [graphInputs, graph, List.map_map, List.map_map]
  rfl

theorem graphInputs_perm (h : OrbitInput dp γ) :
    (graphInputs h).Perm (extended dp γ) := by
  have hn : (graphInputs h).Nodup := by
    apply List.Nodup.of_map packRequest
    rw [graphInputs_eq]
    exact values_nodup h
  apply (List.perm_ext_iff_of_nodup hn (nodup_extended _ _)).mpr
  rintro ⟨τ,w⟩
  constructor
  · intro ha
    obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
    rw [← hu]
    let v := bijection h u
    exact (mem_extended ..).mpr ⟨(mem_selections ..).mp v.2.prop, v.1.prop⟩
  · intro ht
    obtain ⟨hw,hτ⟩ := (mem_extended ..).mp ht
    let v : Extended dp γ := (⟨τ,hτ⟩, ⟨w,(mem_selections ..).mpr hw⟩)
    refine List.mem_map.mpr ⟨(bijection h).symm v, mem_inputs h _, ?_⟩
    rw [Equiv.apply_symm_apply]

/-- Actual dictionary order, with the projection to the two finite column tuples and slot set. -/
theorem batch_graph (h : OrbitInput dp γ) (hc : Sound c) :
    ∃ ys d, batch (graphInputs h) c = some (ys, d) ∧
      ys.map (fun z ↦ (packed z.1, z.2.1)) = (graph h).map Prod.snd ∧
      (ys.map correct).Perm (computeAll dp γ) ∧
      Sound d ∧ Extends c d ∧ Covers d (extended dp γ) := by
  obtain ⟨d,hd,hp,hs,he,hk⟩ := batch_perm (graphInputs_perm h) hc
  refine ⟨_, d, hd, ?_, hp, hs, he, hk⟩
  rw [List.map_map]
  exact graphInputs_eq h

end BMSZ.Construction.LegacyILS
