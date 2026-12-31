import CombUnipotent.Theory.FinePure

/-! # The quaternionic GL block and its scalar smooth model -/

noncomputable section

namespace BMSZ.Theory.FineQuaternion
open BMSZ.Orbit
open FineSections (toParabolic)
open GoodUnitary (Slots)
open CharacterSpace
open scoped Classical

open GLUnitary (standard parabolic inducing FromCharacter)
open Matrix
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {L : A.Linear}

theorem standard_closed (b : DualPart) (K : Type) [DivisionRing K] [TopologicalSpace K] [T2Space K] :
    IsClosed (standard b K : Set (GL (Slots b) K)) := by
  have he : (standard b K : Set (GL (Slots b) K)) =
      ⋂ i : Slots b, ⋂ j : Slots b, ⋂ (_ : j.1 < i.1),
        {g : GL (Slots b) K | g.val i j = 0} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem closed (q : Bool) (b : DualPart) :
    IsClosed (parabolic q b : Set (GLUnitary.Group q b)) := by
  cases q
  · exact standard_closed b ℝ
  · exact standard_closed _ (Quaternion ℝ)

theorem group (q : Bool) (b : DualPart) : IsTopologicalGroup (GLUnitary.Group q b) := by
  cases q <;> unfold GLUnitary.Group <;> infer_instance

theorem hausdorff (q : Bool) (b : DualPart) : T2Space (GLUnitary.Group q b) := by
  cases q <;> unfold GLUnitary.Group <;> infer_instance

theorem inducing_eq (q : Bool) {b : DualPart} {hs : b.SortedGE} (h : q = true)
    (p : A.Paint q (diagram b hs)) : inducing q p = 1 := by
  subst q
  rfl

theorem block (hL : A.Problem.linear L ∈ D.typeA) (hq : L.quaternionic = true)
    (F : GLUnitary.Family L) (hF : F ∈ D.linearFamilies L) (x : L.model.U) :
    Nonempty (FromCharacter (parabolic L.quaternionic L.rows) 1 (F.rep x)) := by
  obtain ⟨p,rfl⟩ := (A.Linear.thm_2_12 hL).2 x
  rw [← inducing_eq _ hq p]
  exact hLinearModels.out F hF p

omit hVogan hLinearModels in
theorem singleton (hL : A.Problem.linear L ∈ D.typeA) (hq : L.quaternionic = true) :
    Subsingleton L.model.U := by
  constructor
  intro x y
  have h := ((GLUnitary.quaternionic_packet hL hq).mp ⟨x⟩).2.2
  exact (Nat.card_eq_one_iff_unique.mp h).1.elim x y

end BMSZ.Theory.FineQuaternion
