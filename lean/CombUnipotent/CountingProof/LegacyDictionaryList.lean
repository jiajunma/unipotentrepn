import CombUnipotent.CountingProof.LegacyDictionary
import CombUnipotent.CountingProof.LegacyPacked
import CombUnipotent.CountingProof.LegacyReport

/-! # The finite dictionary indexed by the two tuples of column strings -/

noncomputable section
namespace DualPart.Counting.LegacyDictionary
open BMSZ.Counting.LegacyFill BMSZ.Counting.LegacyTwist
open BMSZ.Counting.LegacyShapes

variable {xs : DualPart} {γ : RootType}

abbrev DRC := List Word × List Word

def inputs (h : OrbitInput xs γ) : List (Family xs γ) :=
  (choices xs γ).attach.flatMap fun w ↦
    (traces γ (shapes xs γ w.val).1 (shapes xs γ w.val).2).attach.map fun t ↦
      ⟨⟨w.val,(mem_choices h.parity).mp w.prop⟩,runEquiv _ _ _ t⟩

theorem mem_inputs (h : OrbitInput xs γ) (a : Family xs γ) : a ∈ inputs h := by
  rcases a with ⟨⟨w,hw⟩,t⟩
  refine List.mem_flatMap.mpr ⟨⟨w,(mem_choices h.parity).mpr hw⟩,List.mem_attach _ _,?_⟩
  let e := runEquiv γ (shapes xs γ w).1 (shapes xs γ w).2
  exact List.mem_map.mpr ⟨e.symm t,List.mem_attach _ _,
    congrArg (fun v ↦ (⟨⟨w,hw⟩,v⟩ : Family xs γ)) (e.apply_symm_apply t)⟩

theorem inputs_eq (h : OrbitInput xs γ) :
    (inputs h).map (fun t ↦ t.2.val) = byMask xs γ := by
  simp [inputs, List.map_flatMap, byMask, Function.comp_def]
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.attach_map_val (l := choices xs γ)
    (f := fun w ↦ fill γ (shapes xs γ w).1 (shapes xs γ w).2))

def source (a : Family xs γ) : DRC := packed a.2.val

def target (a : Extended xs γ) : DRC × PPSet := (packed a.1.val,a.2.val)

theorem source_injective (xs : DualPart) (γ : RootType) :
    Function.Injective (source (xs := xs) (γ := γ)) := by
  rintro ⟨⟨w,hw⟩,t⟩ ⟨⟨v,hv⟩,u⟩ he
  have ht : t.val = u.val := (packed_eq_iff_of_label
    (t.prop.1.trans u.prop.1.symm)).mp he
  have hx : w = v :=
    Weyl.detects hw hv (t.prop.2.1.symm.trans ((congrArg (fun a : PBP ↦ a.P.shape) ht).trans
      u.prop.2.1))
  subst v
  rw [show t = u from Subtype.ext ht]

theorem target_injective (xs : DualPart) (γ : RootType) :
    Function.Injective (target (xs := xs) (γ := γ)) := by
  intro a b he
  obtain ⟨hs,hw⟩ := Prod.mk.inj he
  exact Prod.ext (packed_injective _ _ _ hs) (Subtype.ext hw)

theorem nodup_inputs (h : OrbitInput xs γ) : (inputs h).Nodup := by
  apply List.Nodup.of_map fun t ↦ t.2.val
  rw [inputs_eq]
  exact (byMask_perm h.parity).nodup_iff.mpr (family_fst_nodup xs γ)

def graph (h : OrbitInput xs γ) : List (DRC × DRC × PPSet) :=
  (inputs h).map fun a ↦ (source a, target (bijection h a))

theorem entry (h : OrbitInput xs γ) (a : Family xs γ) :
    (source a, target (bijection h a)) ∈ graph h :=
  List.mem_map_of_mem (mem_inputs h a)

theorem keys_nodup (h : OrbitInput xs γ) : ((graph h).map Prod.fst).Nodup := by
  rw [graph,List.map_map]
  exact (nodup_inputs h).map (source_injective _ _)

theorem values_nodup (h : OrbitInput xs γ) : ((graph h).map Prod.snd).Nodup := by
  rw [graph,List.map_map]
  exact (nodup_inputs h).map ((target_injective _ _).comp (bijection h).injective)

theorem values_cover (h : OrbitInput xs γ) (a : Extended xs γ) :
    target a ∈ (graph h).map Prod.snd := by
  let t := (bijection h).symm a
  exact List.mem_map.mpr ⟨_,entry h t,congrArg target ((bijection h).apply_symm_apply a)⟩

theorem keys_eq (h : OrbitInput xs γ) :
    (graph h).map Prod.fst = (byMask xs γ).map packed := by
  rw [graph, List.map_map, ← inputs_eq h, List.map_map]
  rfl

def valueList (xs : DualPart) (γ : RootType) :=
  (extended xs γ).map fun r ↦ (packed r.1,r.2)

theorem nodup_valueList (xs : DualPart) (γ : RootType) : (valueList xs γ).Nodup := by
  rw [valueList,List.nodup_map_iff_inj_on (nodup_extended _ _)]
  rintro ⟨t,w⟩ ht ⟨u,v⟩ hu he
  have hg := ((mem_extended _ _ _ _).mp ht).2.1.trans ((mem_extended _ _ _ _).mp hu).2.1.symm
  exact Prod.ext ((packed_eq_iff_of_label hg).mp (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem values_perm (h : OrbitInput xs γ) :
    ((graph h).map Prod.snd).Perm (valueList xs γ) := by
  apply (List.perm_ext_iff_of_nodup (values_nodup h) (nodup_valueList _ _)).mpr
  intro k
  constructor
  · intro hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    let v := bijection h t
    refine List.mem_map.mpr ⟨(v.1.val,v.2.val),?_,rfl⟩
    exact (mem_extended ..).mpr ⟨(mem_selections ..).mp v.2.prop,v.1.prop⟩
  · intro hk
    obtain ⟨⟨u,w⟩,hu,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hw,ht⟩ := (mem_extended ..).mp hu
    exact values_cover h (⟨u,ht⟩,⟨w,(mem_selections ..).mpr hw⟩)

/-- Forward lookup by the two diagram strings, without a selection
or an exterior sign in the key. -/
def get (g : List (DRC × DRC × PPSet)) (d : DRC) : Option (DRC × PPSet) :=
  (g.find? (fun a ↦ decide (a.1 = d))).map Prod.snd

theorem get_eq (h : OrbitInput xs γ) (a : Family xs γ) :
    get (graph h) (source a) = some (target (bijection h a)) := by
  unfold get
  cases he : (graph h).find? (fun z ↦ decide (z.1 = source a)) with
  | none =>
    exact absurd (decide_eq_true (show source a = source a from rfl))
      (List.find?_eq_none.mp he _ (entry h a))
  | some z =>
    have hh := List.find?_some he
    have hk : z.1 = source a := of_decide_eq_true hh
    obtain ⟨u,_,hu⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    subst z
    rw [show u = a from source_injective _ _ hk]
    rfl

theorem get_none_iff (h : OrbitInput xs γ) (d : DRC) :
    get (graph h) d = none ↔ d ∉ (byMask xs γ).map packed := by
  rw [get,← keys_eq h, Option.map_eq_none_iff, List.find?_eq_none]
  simp only [decide_eq_true_eq,List.mem_map,not_exists,not_and]

end DualPart.Counting.LegacyDictionary
