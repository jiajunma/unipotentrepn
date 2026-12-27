import CombUnipotent.Unitary.MatrixPath

/-! # The graph of the corrected recursion on unitary matrix orbits -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {t : PUP} {F E : SYD} {c : Bool} {xs : DualPart} {cv : Bool}

namespace Family
open Representative
variable (A : Family) {μ : YoungDiagram} {pq : Signs}

def relabel {pq z : Signs} (he : pq = z) (x : Representative (A.Q z) μ) :
    Representative (A.Q pq) μ := he.symm ▸ x

theorem label_relabel {pq z : Signs} (he : pq = z) (x : Representative (A.Q z) μ) :
    (A.relabel he x).label.val.val = x.label.val.val := by cases he; rfl

def signedOrbits (μ : YoungDiagram) (pq : Signs) :
    Orbits (A.Q pq) μ ≃ SignFixed μ pq :=
  (classifyOrbits (A.regular pq) μ).trans
    ((Equiv.refl _).subtypeEquiv (fun _ ↦ by simp [A.signature]))

def correspondence (μ : YoungDiagram) (pq : Signs) :
    UnitFixed μ pq ≃ Orbits (A.Q pq) μ :=
  (unitaryFixedEquiv μ pq).trans (A.signedOrbits μ pq).symm

theorem graph (hg : TypeA.Good cv μ.colLens)
    (u : UnitFixed μ pq) (x : Representative (A.Q pq) μ) :
    A.Chain true ⟨μ,cv,u.val,hg⟩ (A.relabel u.property x) ↔
      A.correspondence μ pq u = x.orbit := by
  rw [chain_iff]
  change Path true _ (A.relabel u.property x).label.val.val ↔ _
  rw [label_relabel]
  let e := A.signedOrbits μ pq
  let v := unitaryFixedEquiv μ pq u
  change Path true _ (e x.orbit).val.val ↔ e.symm v = x.orbit
  rw [corrected_graph hg u,Equiv.symm_apply_eq]

theorem count (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k)
    (hg : TypeA.Good cv xs) (pq : Signs) :
    Nat.card (Orbits (A.Q pq) (diagram xs hs)) = unitaryCount cv xs pq :=
  (Nat.card_congr (A.correspondence (diagram xs hs) pq).symm).trans
    (thm_12_5_indices hs hp hg pq).2

end Family

end BMSZ.TypeA.Induction
