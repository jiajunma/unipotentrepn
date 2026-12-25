import CombUnipotent.CountingProof.OddCorrection

/-!
# One sequence of inequalities for D and C

In D the right shape supplies the dot heights in the left painting.
In C the right shape shifted by one column gives lower bounds for the
dot heights, and its first column gives one extra upper bound.
-/

namespace DualPart.OddSwap
open LayerCuts

@[ext] structure Chain where
  t : ℕ → ℕ
  r : ℕ → ℕ
  c : ℕ → ℕ

namespace Chain

variable {P Q : YoungDiagram} {p q : ℕ → ℕ} {A : Chain}

def cuts (A : Chain) (q : ℕ → ℕ) : Cuts := ⟨q,A.t,A.r,A.c⟩

abbrev Valid (A : Chain) (p q : ℕ → ℕ) := (A.cuts q).Valid p

theorem Valid.col (h : A.Valid p q) (j : ℕ) :
    q j ≤ A.t j ∧ A.t j ≤ A.r j ∧ A.r j ≤ A.c j ∧ A.c j ≤ p j ∧
    A.c j ≤ A.r j+1 ∧ p j ≤ A.c j+1 := LayerCuts.Cuts.Valid.col h j

theorem Valid.next (h : A.Valid p q) (j : ℕ) :
    A.t (j+1) ≤ q j ∧ A.r (j+1) ≤ A.t j ∧ A.c (j+1) ≤ A.c j :=
  LayerCuts.Cuts.Valid.next h j

abbrev Diagrams (P Q : YoungDiagram) := {A : Chain // A.Valid P.colLen Q.colLen}

abbrev Symplectic (P Q : YoungDiagram) :=
  {A : Chain // A.Valid P.colLen (fun j ↦ Q.colLen (j+1)) ∧ A.t 0 ≤ Q.colLen 0}

def ofTable (T : Table .D P Q) : Chain := ⟨T.left.t,T.left.r,T.left.c⟩

theorem format (T : Table .D P Q) :
    T.left.z = Q.colLen ∧ T.right.z = Q.colLen ∧ T.right.t = Q.colLen ∧
    T.right.r = Q.colLen ∧ T.right.c = Q.colLen := by
  have h := T.allowedQ
  have hc := (h.2.2.2 (by decide)).symm
  have hr := (h.2.2.1 (by decide)).symm.trans hc
  have ht := (h.2.1 (by decide)).symm.trans hr
  have hz := (h.1 (by decide)).symm.trans ht
  exact ⟨T.same.trans hz,hz,ht,hr,hc⟩

theorem valid_ofTable (T : Table .D P Q) : (ofTable T).Valid P.colLen Q.colLen := by
  change Cuts.Valid ⟨Q.colLen,T.left.t,T.left.r,T.left.c⟩ P.colLen
  rw [← (format T).1]
  exact T.validP

def toTable (a : Diagrams P Q) : Table .D P Q where
  left := a.val.cuts Q.colLen
  right := ⟨Q.colLen,Q.colLen,Q.colLen,Q.colLen⟩
  validP := a.property
  validQ := by
    constructor
    · intro j; simp
    · intro j; simp [Q.colLen_anti j (j+1) (Nat.le_succ _)]
  allowedP := by simp [Cuts.Allowed,DRCSymbol.allowed]
  allowedQ := by simp [Cuts.Allowed,DRCSymbol.allowed]
  same := rfl

def dEquiv (P Q : YoungDiagram) : PBPSet .D P Q ≃ Diagrams P Q :=
  (tableEquiv .D P Q).trans
    { toFun := fun T ↦ ⟨ofTable T,valid_ofTable T⟩
      invFun := toTable
      left_inv := by
        intro T
        obtain ⟨hl,hz,ht,hr,hc⟩ := format T
        exact Table.ext (Cuts.ext hl.symm rfl rfl rfl) (Cuts.ext hz.symm ht.symm hr.symm hc.symm)
      right_inv := fun _ ↦ rfl }

def ofTableC (T : Table .C P Q) : Chain := ⟨T.left.z,T.left.r,T.left.c⟩

theorem formatC (T : Table .C P Q) :
    T.left.t = T.left.z ∧ T.right.z = T.left.z ∧ T.right.t = Q.colLen ∧
    T.right.r = Q.colLen ∧ T.right.c = Q.colLen := by
  have h := T.allowedQ
  have hc := (h.2.2.2 (by decide)).symm
  have hr := (h.2.2.1 (by decide)).symm.trans hc
  have ht := (h.2.1 (by decide)).symm.trans hr
  exact ⟨T.allowedP.1 (by decide),T.same.symm,ht,hr,hc⟩

theorem valid_ofTableC (T : Table .C P Q) :
    (ofTableC T).Valid P.colLen (fun j ↦ Q.colLen (j+1)) ∧ (ofTableC T).t 0 ≤ Q.colLen 0 := by
  obtain ⟨hl,hz,ht,hr,hc⟩ := formatC T
  have hq (j : ℕ) : T.left.z j ≤ Q.colLen j := by
    rw [← ht,← hz]
    exact (T.validQ.col j).1
  refine ⟨⟨?_,?_⟩,hq 0⟩
  · intro j
    have h := (T.validQ.next j).1
    have k := T.validP.col j
    rw [ht,hz] at h
    rw [hl] at k
    exact ⟨h,k.2⟩
  · intro j
    have h := T.validP.next j
    rw [hl] at h
    exact ⟨hq (j+1),h.2⟩

def toTableC (a : Symplectic P Q) : Table .C P Q where
  left := ⟨a.val.t,a.val.t,a.val.r,a.val.c⟩
  right := ⟨a.val.t,Q.colLen,Q.colLen,Q.colLen⟩
  validP := by
    constructor
    · exact fun j ↦ ⟨le_rfl,(Valid.col a.property.1 j).2⟩
    · intro j
      have h := Valid.next a.property.1 j
      exact ⟨h.1.trans (Valid.col a.property.1 j).1,h.2⟩
  validQ := by
    constructor
    · intro j
      have h : a.val.t j ≤ Q.colLen j := by
        cases j with
        | zero => exact a.property.2
        | succ j => exact (Valid.next a.property.1 j).1
      simp [h]
    · intro j
      have h : Q.colLen (j+1) ≤ a.val.t j := (Valid.col a.property.1 j).1
      simp [h,Q.colLen_anti j (j+1) (Nat.le_succ _)]
  allowedP := by simp [Cuts.Allowed,DRCSymbol.allowed]
  allowedQ := by simp [Cuts.Allowed,DRCSymbol.allowed]
  same := rfl

def cEquiv (P Q : YoungDiagram) : PBPSet .C P Q ≃ Symplectic P Q :=
  (tableEquiv .C P Q).trans
    { toFun := fun T ↦ ⟨ofTableC T,valid_ofTableC T⟩
      invFun := toTableC
      left_inv := by
        intro T
        obtain ⟨hl,hz,ht,hr,hc⟩ := formatC T
        exact Table.ext (Cuts.ext rfl hl.symm rfl rfl) (Cuts.ext hz.symm ht.symm hr.symm hc.symm)
      right_inv := fun _ ↦ rfl }

end Chain
end DualPart.OddSwap
