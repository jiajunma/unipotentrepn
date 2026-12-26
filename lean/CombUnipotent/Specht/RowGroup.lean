import CombUnipotent.Specht.StringRows

/-! # Stabilizer of a word as a product of symmetric groups on the fibers -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

variable {I J : Type}

def restrictFiber (x : I → J) :
    fixPerm x →* ((j : J) → Perm {i // x i = j}) where
  toFun g j := g.val.subtypePerm fun i ↦ by rw [mem_fixPerm.mp g.prop i]
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrict_injective (x : I → J) : Function.Injective (restrictFiber x) := by
  intro g h he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact congrArg Subtype.val (Equiv.congr_fun (congrFun he (x i)) ⟨i,rfl⟩)

theorem restrict_surjective (x : I → J) : Function.Surjective (restrictFiber x) := by
  intro s
  let e := Equiv.sigmaFiberEquiv x
  let g := e.permCongr (Perm.sigmaCongrRight s)
  have he (j) (a : {i // x i = j}) : g a.val = (s j a).val := by
    rcases a with ⟨i,rfl⟩
    rfl
  have hg : g ∈ fixPerm x := by
    intro i
    exact (s (x i) ⟨i,rfl⟩).prop
  exact ⟨⟨g,hg⟩,funext fun j ↦ Equiv.ext fun a ↦ Subtype.ext (he j a)⟩

def fibers (x : I → J) : fixPerm x ≃* ((j : J) → Perm {i // x i = j}) :=
  MulEquiv.ofBijective (restrictFiber x) ⟨restrict_injective x,restrict_surjective x⟩

def rowLetters (t : Tableau n P) (j : Fin (P.colLen 0)) :
    {i // rowWord t i = j} ≃ Fin (P.rowLen j) := by
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype,rowLen_eq_count t]
  congr 1

theorem row_group (t : Tableau n P) : columnGroup (transposeTableau t) = fixPerm (rowWord t) := by
  ext g
  change (∀ i, (t (g i)).val.1 = (t i).val.1) ↔ ∀ i, rowWord t (g i) = rowWord t i
  exact forall_congr' fun _ ↦ ⟨fun h ↦ Fin.ext h,fun e ↦ congrArg Fin.val e⟩

abbrev YoungGroup (P : YoungDiagram) := (i : Fin (P.colLen 0)) → Perm (Fin (P.rowLen i))

def wordProduct (t : Tableau n P) : fixPerm (rowWord t) ≃* YoungGroup P :=
  (fibers _).trans (MulEquiv.piCongrRight fun i ↦ (rowLetters t i).permCongrHom)

def groupProduct (t : Tableau n P) : columnGroup (transposeTableau t) ≃* YoungGroup P :=
  (MulEquiv.subgroupCongr (row_group t)).trans (wordProduct t)

def weightProduct {p : ℕ} (t : Tableau n P) (h : Coset p (weight t)) :
    fixPerm (weight t) ≃* YoungGroup P :=
  (MulEquiv.subgroupCongr (perm_spectrum h t rfl)).trans (groupProduct (rows t))

end BMSZ.Counting.Labels
