import CombUnipotent.Unitary.Enumerate

/-! # Nonempty disjoint signed supports for an arbitrary GL orbit -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

/-- Read the GL column heights from the end, as in Levi.raw_step. -/
def support (E : SYD) : DualPart → Finset SYD
  | [] => {E}
  | k :: bs => (support E bs).biUnion (step k)

def recover (F : SYD) : DualPart → SYD
  | [] => F
  | k :: bs => recover (erase k F) bs

theorem support_step :
    F ∈ support E (k :: bs) ↔ ∃ G ∈ support E bs, Extends k G F := by
  simp only [support,mem_biUnion,mem_step]

theorem supported (E : SYD) (bs : DualPart) : (support E bs).Nonempty := by
  induction bs with
  | nil => exact singleton_nonempty _
  | cons k bs ih =>
    obtain ⟨G,hG⟩ := ih
    obtain ⟨F,hF⟩ := step_nonempty k G
    exact ⟨F,support_step.mpr ⟨G,hG,mem_step.mp hF⟩⟩

theorem erase_all (h : F ∈ support E bs) : recover F bs = E := by
  induction bs generalizing F with
  | nil => exact mem_singleton.mp h
  | cons k bs ih =>
    obtain ⟨G,hG,t⟩ := support_step.mp h
    rw [recover,t.recover,ih hG]

theorem support_signature (h : F ∈ support E bs) : sig F = addPair (sig E) bs.sum := by
  induction bs generalizing F with
  | nil =>
    rw [mem_singleton.mp h]
    rfl
  | cons k bs ih =>
    obtain ⟨G,hG,t⟩ := support_step.mp h
    rw [t.signature,ih hG,List.sum_cons]
    simp only [addPair,Prod.mk.injEq]
    omega

theorem support_columns (h : F ∈ support E bs) : cols F = glRaw E.cols bs := by
  induction bs generalizing F with
  | nil => rw [mem_singleton.mp h,glRaw_nil E.sorted]
  | cons k bs ih =>
    obtain ⟨G,hG,t⟩ := support_step.mp h
    rw [t.columns,ih hG,Levi.raw_step E.cols k bs]

theorem separated (he : E ≠ G) (bs : DualPart) :
    Disjoint (support E bs) (support G bs) :=
  disjoint_left.mpr (fun _ hh hg ↦ he ((erase_all hh).symm.trans (erase_all hg)))

theorem support_injective (bs : DualPart) : Function.Injective (fun E ↦ support E bs) := by
  intro E G he
  change support E bs = support G bs at he
  obtain ⟨F,hF⟩ := supported E bs
  exact (erase_all hF).symm.trans (erase_all (he ▸ hF))

end BMSZ.TypeA.Induction
