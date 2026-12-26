import CombUnipotent.CountingProof.Standalone

/-! # What changes in the historical lifting algorithm

Use the published exponent on the entire computed descent chain, including
the input twist for a selected first pair and both branches of a split lift.
All comparisons below are for the same input painting and decoration.
-/

namespace ILS

theorem unmark_relabel (E : ILS) (γ : RootType) :
    (E.relabel γ).unmark = E.unmark := by
  apply List.ext_getElem
  · simp [unmark,relabel]
  intro i h k
  simp only [unmark,List.getElem_map]
  exact relabel_natAbs E γ i (by simpa [unmark] using k)

theorem signedRows_relabel (E : ILS) (γ : RootType) :
    (E.relabel γ).signedRows = E.signedRows := by
  funext i
  rw [signedRows,signedRows,unmark_relabel]

/-- In the smallest nontrivial lift the two markings differ. -/
theorem standalone_rank_one :
    thetaLiftPublished [(1,0)] .M 1 1 = [[(0,0),(1,0)]] ∧
    thetaLift [(1,0)] .M 1 1 = [[(0,0),(-1,0)]] := by decide +kernel

end ILS

namespace ACResult

def forgetMarks (ac : ACResult) := ac.map fun (n,E) ↦ (n,E.unmark)

theorem forgetMarks_relabel (ac : ACResult) (γ : RootType) :
    (ac.relabel γ).forgetMarks = ac.forgetMarks := by
  simp [forgetMarks,relabel,Function.comp_def,ILS.unmark_relabel]

theorem isMultiplicityFree_relabel (ac : ACResult) (γ : RootType) :
    (ac.relabel γ).IsMultiplicityFree ↔ ac.IsMultiplicityFree := by
  simp [IsMultiplicityFree,relabel,List.pairwise_map,ILS.signedRows_relabel]

theorem relabel_perm (ac bc : ACResult) (γ : RootType) :
    (ac.relabel γ).Perm (bc.relabel γ) ↔ ac.Perm bc := by
  constructor
  · intro h
    simpa only [relabel_involutive] using
      (show ((ac.relabel γ).relabel γ).Perm ((bc.relabel γ).relabel γ) from h.map _)
  · exact fun h ↦ h.map _

end ACResult

namespace PBP

def oldCycle (τ : PBP) (w : PPSet) : ACResult :=
  match τ.descentChain? with
  | some (base,ts) => AC.foldPublished base.γ (toACChain ts w)
  | none => []

theorem cycle_from_old (τ : PBP) (w : PPSet) :
    τ.cycle w = (τ.oldCycle w).relabel τ.γ := by
  obtain ⟨base,ts,h,_⟩ := τ.descentChain_success
  rw [oldCycle,h]
  exact Option.some.inj ((τ.computeAC_eq w).symm.trans (computeAC_relabel h w))

theorem old_cycle_support (τ : PBP) (w : PPSet) :
    (τ.cycle w).forgetMarks = (τ.oldCycle w).forgetMarks := by
  rw [cycle_from_old,ACResult.forgetMarks_relabel]

theorem old_cycle_perm {τ υ : PBP} (h : τ.γ = υ.γ) (w v : PPSet) :
    (τ.cycle w).Perm (υ.cycle v) ↔ (τ.oldCycle w).Perm (υ.oldCycle v) := by
  rw [cycle_from_old,cycle_from_old,h,ACResult.relabel_perm]

theorem old_cycle_CD (τ : PBP) (w : PPSet) (h : τ.γ = .C ∨ τ.γ = .D) :
    τ.cycle w = τ.oldCycle w := by
  rw [cycle_from_old]
  simp [ACResult.relabel,fun E ↦ ILS.relabel_CD E τ.γ h]

end PBP

namespace DualPart

theorem old_cycle_nonzero {dp : DualPart} {γ : RootType} {τ : PBP} {w : PPSet}
    (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    τ.oldCycle w ≠ [] ∧ (τ.oldCycle w).IsMultiplicityFree := by
  have hh := cycle_nonzero h ht
  rw [PBP.cycle_from_old,ACResult.isMultiplicityFree_relabel] at hh
  exact ⟨fun he ↦ hh.1 (by rw [he]; rfl),hh.2⟩

end DualPart
