import CombUnipotent.Unitary.IncidenceCriterion
import CombUnipotent.CountingProof.ATower

/-! # Iterating actual tensor incidence along the descent of a PUP -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {t : PUP} {F E : SYD} {c : Bool} {xs : DualPart} {cv : Bool}

/-- At each adjacent pair of groups require tensor incidence as opposed
to presupposing any rule for the signed rows. -/
inductive Path (c : Bool) : PUP → SYD → Prop
  | base {t : PUP} (he : t.shape.colLens = []) : Path c t []
  | step {t : PUP} {a : ℕ} {xs : DualPart} {F E : SYD}
      (hc : t.shape.colLens = a::xs) (hs : sig F = t.group.2)
      (hi : Moment.Incident c a xs F E) (ht : Path c t.descend E) : Path c t F

theorem empty_iff (t : PUP) : t.shape.colLens = [] ↔ t.signData = [] := by
  rw [← t.shape_eq]
  cases t.signData <;> simp [cols]

theorem Path.tracks (h : Path c t F) : Profile.Tracks c t.signData F := by
  induction h with
  | @base t he =>
    rw [(empty_iff t).mp he]
    exact ⟨rfl,fun j ↦ by
      rw [Profile.observed_eq]
      simp [powers,sig,Profile.adjust]⟩
  | @step t a xs F E hc hs hi ht ih =>
    obtain ⟨hf,rfl⟩ := hi.necessary
    rw [PUP.descend_eq] at ih
    exact Profile.tracks_step (hf.trans (t.shape_eq.trans hc).symm)
      (hs.trans (PUP.signature_eq t).symm) ih

theorem of_tracks (h : Profile.Tracks c t.signData F) : Path c t F := by
  generalize hx : t.shape.colLens = xs
  induction xs generalizing t F with
  | nil =>
    rw [(empty_iff t).mp hx] at h
    have hF : F = [] := by
      have hf := h.1
      cases F <;> simp_all [cols]
    rw [hF]
    exact .base hx
  | cons a xs ih =>
    have hh : t.descend.shape.colLens = xs :=
      (shift_cols t.shape).trans (congrArg List.tail hx)
    refine .step hx (h.signature.trans t.signature_eq) (E := Profile.source c F)
      (Moment.incident_iff.mpr ⟨h.1.trans (t.shape_eq.trans hx),rfl⟩) (ih ?_ hh)
    rw [PUP.descend_eq]
    exact h.down

theorem path_iff : Path c t F ↔ Profile.Tracks c t.signData F := ⟨Path.tracks,of_tracks⟩

theorem corrected_path : Path true t F ↔ F = t.signData := path_iff.trans Profile.corrected_iff

theorem printed_path (t : PUP) :
    (∃! F, Path false t F) ↔ ∀ i, Profile.Room t.signData i := by
  simp_rw [path_iff]
  exact Profile.printed_iff _

theorem Path.unique (h : Path c t E) (k : Path c t F) : E = F :=
  h.tracks.unique k.tracks

/-- The domain and target of the corrected recursion at the level of
signed orbits, including the chosen signature and the zero group. -/
theorem corrected_graph {μ : YoungDiagram} (hg : TypeA.Good cv μ.colLens)
    {pq : Signs} (u : UnitFixed μ pq) (o : SignFixed μ pq) :
    Path true ⟨μ,cv,u.val,hg⟩ o.val.val ↔ unitaryFixedEquiv μ pq u = o := by
  rw [corrected_path]
  refine ⟨fun h ↦ Subtype.ext (Subtype.ext h.symm),?_⟩
  rintro rfl
  rfl

theorem signed_bijection (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k)
    (hg : TypeA.Good cv xs) (pq : Signs) :
    ∃ e : UnitFixed (diagram xs hs) pq ≃ SignFixed (diagram xs hs) pq,
      ∀ u o, Path true (pupFixed hs hp hg pq u) o.val.val ↔ e u = o := by
  exact ⟨unitaryFixedEquiv _ _,fun u o ↦ corrected_graph (pupFixed hs hp hg pq u).good u o⟩

end BMSZ.TypeA.Induction
