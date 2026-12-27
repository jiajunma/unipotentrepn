import CombUnipotent.MYD.LegacyAC
import CombUnipotent.Orbit.Algorithm

/-!
# The partial indexing operation and shared cache in standalone.compute_AC

The row loops and the two published lift exponents are the definitions
in MYD and MYD.Relabel. Here we retain the possible indexing failure of
theta_lift_ils and the read and write branches of the outer recursion.
-/

noncomputable section
namespace BMSZ.Construction.LegacyILS
open DualPart
open scoped Classical

variable {dp : DualPart} {γ : RootType} {τ υ : PBP} {w v : PPSet}

/-- Both target branches read irr_s[0] exactly in these cases. -/
def readsHead (F : ILS) (γ : RootType) (p : ℤ) : Prop :=
  let a := p - F.sign.1 - F.firstColSign.2
  let b := p - F.sign.2 - F.firstColSign.1
  (γ = .C ∨ γ = .M) ∧ ¬(a ≥ 0 ∧ b ≥ 0) ∧
    ((a,b) = (-1,-1) ∨ (a,b) = (-2,0) ∨ (a,b) = (0,-2))

def lift? (F : ILS) (γ : RootType) (p q : ℤ) : Option (List ILS) :=
  if readsHead F γ p ∧ F = [] then none else some (F.thetaLiftPublished γ p q)

theorem index_failure (F : ILS) (γ : RootType) (p q : ℤ) :
    lift? F γ p q = none ↔ F = [] ∧ (γ = .C ∨ γ = .M) ∧ p = -1 := by
  cases F with
  | cons => simp [lift?]
  | nil =>
    simp only [lift?,readsHead,ILS.sign,ILS.firstColSign,List.zipIdx_nil,List.foldl_nil,
      sub_zero,Prod.mk.injEq]
    split
    · next h =>
      have hp : p = -1 := by omega
      simp [h.1,hp]
    · next h =>
      simp only [Option.some_ne_none, true_and, false_iff]
      rintro ⟨hg,rfl⟩
      exact h (by simp [hg])

theorem lift_safe (F : ILS) (γ : RootType) (p : ℕ) (q : ℤ) :
    lift? F γ p q = some (F.thetaLiftPublished γ p q) := by
  have ht : lift? F γ p q ≠ none := by rw [ne_eq,index_failure]; omega
  unfold lift? at ht ⊢
  split
  · next h => exact (ht (ite_eq_left h)).elim
  · rfl

/-- This guard applies to the possibly pre-twisted tuple. -/
def loop? (τ : PBP) (w : PPSet) : ACResult → Option ACResult
  | [] => some []
  | (c,E) :: L => do
    let F := if (τ.γ = .C ∨ τ.γ = .M) ∧ 0 ∈ w then E.twistBD (-1) (-1) else E
    let ls ← lift? F τ.γ τ.signature.1 τ.signature.2
    let rest ← loop? τ w L
    return (ls.map fun G ↦
      (c, if (τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D) ∧ τ.epsilon ≠ 0
        then G.twistBD 1 (-1) else G)) ++ rest

theorem loop_safe (τ : PBP) (w : PPSet) (L : ACResult) :
    loop? τ w L = some (LegacyAC.loop τ w L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨c,E⟩ := a
    rw [loop?]
    simp only [lift_safe,ih,Option.bind_eq_bind,Option.bind_some,LegacyAC.loop,List.flatMap_cons]
    rfl

/-- None is the common key for an absent and an empty selection. -/
def normalize (w : PPSet) : Option PPSet := if w = ∅ then none else some w

theorem normalize_get (w : PPSet) : (normalize w).getD ∅ = w := by
  unfold normalize
  split <;> simp_all

abbrev Key := ((PaintedYoungDiagram × PaintedYoungDiagram) × RootType) × Option PPSet
def key (τ : PBP) (w : PPSet) : Key := (((τ.P,τ.Q),τ.γ),normalize w)

theorem key_eq_iff : key τ w = key υ v ↔ τ = υ ∧ w = v := by
  constructor
  · simp only [key,Prod.mk.injEq]
    rintro ⟨⟨⟨hp,hq⟩,hg⟩,hw⟩
    have he := congrArg (fun a : Option PPSet ↦ a.getD ∅) hw
    exact ⟨PBP.ext'' hg hp hq,by simpa only [normalize_get] using he⟩
  · rintro ⟨rfl,rfl⟩; rfl

abbrev Cache := Key → Option ACResult
def empty : Cache := fun _ ↦ none

/-- No condition is imposed on keys not reached by any extended painting. -/
def Sound (c : Cache) : Prop :=
  ∀ {dp γ} {τ : PBP} {w : PPSet}, (τ,w) ∈ extended dp γ →
    ∀ {L}, c (key τ w) = some L → L = τ.oldCycle w

theorem sound_empty : Sound empty := by
  intro _ _ _ _ _ _ h
  contradiction

def write (c : Cache) (τ : PBP) (w : PPSet) (L : ACResult) : Cache :=
  fun k ↦ if k = key τ w then some L else c k

theorem sound_write {c : Cache} (hc : Sound c) (τ : PBP) (w : PPSet) :
    Sound (write c τ w (τ.oldCycle w)) := by
  intro dp γ υ v hv L h
  rw [write] at h
  split at h
  · next he =>
    obtain ⟨rfl,rfl⟩ := key_eq_iff.mp he
    exact (Option.some.inj h).symm
  · exact hc hv h

theorem total_zero (τ : PBP) :
    τ.P.shape.card + τ.Q.shape.card = 0 ↔ τ.depth = 0 := by
  rw [Nat.add_eq_zero_iff,BMSZ.Orbit.empty_card,BMSZ.Orbit.empty_card,τ.depth_zero]

/-- The recursion checks for an empty diagram before consulting the
cache. On a nonempty diagram even a hit first computes the descent. -/
def run : ℕ → PBP → PPSet → Cache → Option (ACResult × Cache)
  | 0,τ,_,c =>
    if τ.P.shape.card + τ.Q.shape.card = 0 then some (AC.base τ.γ,c) else none
  | n+1,τ,w,c =>
    if τ.P.shape.card + τ.Q.shape.card = 0 then some (AC.base τ.γ,c)
    else do
      let υ ← LegacyAC.descend τ
      match c (key τ w) with
      | some L => return (L,c)
      | none =>
        let (L,d) ← run n υ ((normalize (w.descend τ.γ)).getD ∅) c
        let M ← loop? τ w L
        return (M,write d τ w M)

def Extends (c d : Cache) : Prop := ∀ k L, c k = some L → d k = some L

variable {c : Cache}

theorem run_eq (ht : (τ,w) ∈ extended dp γ) (hc : Sound c) :
    ∃ d, run τ.depth τ w c = some (τ.oldCycle w,d) ∧ Sound d ∧ Extends c d ∧
      (τ.depth ≠ 0 → d (key τ w) = some (τ.oldCycle w)) := by
  generalize hd : τ.depth = n
  induction n generalizing dp γ τ w with
  | zero =>
    refine ⟨c,?_,hc,fun _ _ h ↦ h,by simp⟩
    rw [run,ite_eq_left ((total_zero τ).mpr hd),LegacyAC.old_base hd]
  | succ n ih =>
    have hn : τ.depth ≠ 0 := by omega
    rw [run,ite_eq_right (mt (total_zero τ).mp hn),LegacyAC.descend_eq ht]
    cases he : c (key τ w) with
    | some L =>
      have hl := hc ht he
      subst L
      exact ⟨c,rfl,hc,fun _ _ h ↦ h,fun _ ↦ he⟩
    | none =>
      have hs := τ.isDescent_descended
      have ht' := descend_mem_extended ht hs
      rw [← ((mem_extended _ _ _ _).mp ht).2.1] at ht'
      obtain ⟨d,hd',hsd,hed,_⟩ := ih ht' (by have := hs.depth hn; omega)
      refine ⟨write d τ w (τ.oldCycle w),?_,sound_write hsd _ _,?_,?_⟩
      · simp only [Option.bind_eq_bind,Option.bind_some,normalize_get,hd',loop_safe,
          ← LegacyAC.old_step hs hn]
        rfl
      · intro k L hk
        have hne : k ≠ key τ w := by rintro rfl; rw [he] at hk; contradiction
        rw [write,ite_eq_right hne]
        exact hed k L hk
      · intro _
        simp [write]

def compute (τ : PBP) (wp : Option PPSet) (c : Cache := empty) :=
  run τ.depth τ (wp.getD ∅) c

theorem compute_eq (ht : (τ,w) ∈ extended dp γ) (hc : Sound c) :
    (compute τ (normalize w) c).map Prod.fst = some (τ.oldCycle w) := by
  obtain ⟨d,hd,_⟩ := run_eq ht hc
  rw [compute,normalize_get,hd]
  rfl

theorem corrected (ht : (τ,w) ∈ extended dp γ) (hc : Sound c) :
    (compute τ (normalize w) c).map (fun z ↦ z.1.relabel γ) = some (τ.cycle w) := by
  obtain ⟨d,hd,_⟩ := run_eq ht hc
  rw [compute,normalize_get,hd,Option.map_some,τ.cycle_from_old,((mem_extended ..).mp ht).2.1]

theorem none_eq_empty (τ : PBP) (c : Cache) :
    compute τ none c = compute τ (some ∅) c := rfl

theorem normalize_eq (τ : PBP) (wp : Option PPSet) (c : Cache) :
    compute τ (normalize (wp.getD ∅)) c = compute τ wp c := by
  simp only [compute,normalize_get]

/-- A supplied entry is read verbatim on a nonempty diagram. -/
theorem hit {L : ACResult} (ht : (τ,w) ∈ extended dp γ) (hn : τ.depth ≠ 0)
    (hc : c (key τ w) = some L) : compute τ (normalize w) c = some (L,c) := by
  rw [compute,normalize_get]
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [he,run,ite_eq_right (mt (total_zero τ).mp hn),LegacyAC.descend_eq ht]
  simp only [Option.bind_eq_bind,Option.bind_some,hc]
  rfl

/-- An empty diagram never consults or changes even an arbitrary cache. -/
theorem base (hn : τ.depth = 0) (wp : Option PPSet) (c : Cache) :
    compute τ wp c = some (AC.base τ.γ,c) := by
  rw [compute,hn,run,ite_eq_left ((total_zero τ).mpr hn)]

/-- In particular the actual default argument is sound. -/
theorem fresh (wp : Option PPSet) (ht : (τ,wp.getD ∅) ∈ extended dp γ) :
    ∃ d, compute τ wp = some (τ.oldCycle (wp.getD ∅),d) ∧ Sound d :=
  let ⟨d,h,hs,_⟩ := run_eq ht sound_empty
  ⟨d,h,hs⟩

end BMSZ.Construction.LegacyILS
