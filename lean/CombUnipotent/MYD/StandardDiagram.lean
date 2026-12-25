import CombUnipotent.MYD.Singleton

/-! # Reversing the strict two-step lift on marked diagrams -/

namespace ILS
open BMSZ.Orbit.SYD

theorem mark_post (E : ILS) (e : Fin 2) :
    mark (E.outerPost e) = ((mark E).1, if e = 1 then -(mark E).2 else (mark E).2) := by
  cases E <;> by_cases he : e = 1 <;>
    simp [mark,outerPost,he,twistBD,List.mapIdx_cons,twistBDRow]

theorem mark_det (E : ILS) (e : Fin 2) :
    mark (E.innerPreTwist e) = if e = 1 then (-(mark E).1,-(mark E).2) else mark E := by
  cases E <;> by_cases he : e = 1 <;>
    simp [mark,innerPreTwist,he,twistBD,List.mapIdx_cons,twistBDRow]

theorem mark_signed (E : ILS) (a e : Fin 2) :
    mark ((E.outerPost a).innerPreTwist e) =
      lemma_11_1_signed_first_entry (mark E).1 (mark E).2 a e := by
  rw [mark_det,mark_post]
  rfl

theorem mark_unsigned {E : ILS} {a e : Fin 2} {p q : ℤ}
    (he : mark E = lemma_11_1_signed_first_entry p q a e) :
    mark ((E.innerPreTwist e).outerPost a) = (p,q) := by
  rw [mark_post,mark_det,he]
  unfold lemma_11_1_signed_first_entry
  dsimp only
  split_ifs <;> simp

theorem mark_cons_tail {E : ILS} (h : E ≠ []) : mark E :: E.tail = E := by
  cases E with
  | nil => contradiction
  | cons => rfl

end ILS

namespace PBP
open BMSZ.Orbit.SYD
variable {τ σ : PBP} {n : ℕ} {E F : ILS} {L : ACResult} {e : Fin 2}

/-- Formula (11.11) after the determinant on the smaller diagram. -/
def stitch (τ : PBP) (n : ℕ) (F : ILS) : ILS :=
  ILS.outerPost (τ.paperTailSignature ::
    ILS.charTwistCM (((n : ℤ),(n : ℤ)) :: F) τ.paperGammaTau) τ.epsilon

theorem standard_singleton (τ : PBP) (n : ℕ) (h : L.pre e = [(1,F)]) :
    τ.standardCycle L e n = [(1,τ.stitch n F)] := by
  have hp : 0 ≤ τ.paperTailSignature.1 ∧ 0 ≤ τ.paperTailSignature.2 := by
    rw [← τ.tailExp_cast]; exact ⟨by omega,by omega⟩
  rw [standardCycle,h,ACResult.family,ite_eq_left hp]
  unfold stitch ILS.outerPost
  by_cases he : τ.epsilon = 1 <;> simp only [he,ite_true,ite_false] <;> rfl

theorem mark_stitch (τ : PBP) (n : ℕ) (F : ILS) (e : Fin 2) :
    mark ((τ.stitch n F).innerPreTwist e) =
      lemma_11_1_signed_first_entry τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon e :=
  ILS.mark_signed _ _ _

theorem stitch_cancel (hs : τ.paperTailSignature = σ.paperTailSignature)
    (he : τ.epsilon = σ.epsilon) (hh : τ.stitch n E = σ.stitch n F) : E = F := by
  have hg : τ.paperGammaTau = σ.paperGammaTau := by rw [paperGammaTau,paperGammaTau,hs]
  rw [stitch,stitch,hs,hg,he] at hh
  have ha := congrArg (fun G : ILS ↦ G.outerPost σ.epsilon) hh
  simp only [ILS.outerPost_twice,List.cons.injEq,true_and] at ha
  exact List.tail_eq_of_cons_eq (ILS.charTwistCM_injective _ ha)

end PBP

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {τ υ ρ : PBP} {w : PPSet} {b : Bool} {e : Fin 2}

theorem bd_mid_type (t : BDParam (x :: dp) b τ w)
    (h : OrbitInput (x :: dp) (bdLabel b)) (u : τ.IsDescent υ) :
    υ.γ = (bdLabel b).dualDescent := by
  rw [((bd_tail h t.paint).middle u).2]
  rcases bd_cases t.type with ⟨rfl,hb|hb⟩|⟨rfl,hd⟩
  · rw [hb]; rfl
  · rw [hb]; rfl
  · rw [hd]; rfl

theorem bd_nonzero (h : OrbitInput (x :: dp) (bdLabel b))
    (t : BDParam (x :: dp) b τ w) : τ.depth ≠ 0 := by
  rw [Ne,depth_iff (h.of_ordinary t.type.symm) t.mem]
  have hp := h.head_pos
  rcases t.orthogonal with (hb|hb)|hb <;> simp [hb,orbitDim,oddDimension] <;> omega

theorem bd_mid_zero (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hz : orbitDim (y :: dp) (bdLabel b).dualDescent = oddDimension (bdLabel b).dualDescent) :
    b = false ∧ y = 1 ∧ dp = [] := by
  have hy := h.tail.head_pos
  cases b <;> simp [bdLabel,RootType.dualDescent,orbitDim,oddDimension] at hz ⊢
  · cases dp with
    | nil => simp at hz ⊢; omega
    | cons z zs =>
      have hp := h.tail.tail.head_pos
      simp at hz; omega
  · omega

theorem BDParam.standard (t : BDParam (x :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hq : Quasi (x :: y :: dp) (bdLabel b))
    (hn : orbitDim (y :: dp) (bdLabel b).dualDescent ≠ oddDimension (bdLabel b).dualDescent)
    (u : τ.IsDescent υ) (v : υ.IsDescent ρ) :
    τ.cycle w = τ.standardCycle (ρ.cycle w.descendCM) w.epsilon
      (standardParameter (y :: dp) (bdLabel b).dualDescent) := by
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have ht := bd_tail h t.paint
  have hy : υ.depth ≠ 0 := by rw [Ne,depth_iff hi hu,bd_mid_type t h u]; exact hn
  have he := lemma_11_5_a hi hu ht u v (bd_nonzero h t) hy (hq.strict_bd h).ne'
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (ht.middle u).1,
    bd_mid_type t h u] at he
  exact he

theorem bd_choice_iff (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hq : Quasi (x :: y :: dp) (bdLabel b)) :
    w.prepend e ∈ selections (x :: y :: dp) (bdLabel b) ↔
      w ∈ selections dp (bdLabel b) ∧ (e = 1 → b = true ∨ dp ≠ []) := by
  have hm : (bdLabel b).dualDescent = .C ∨ (bdLabel b).dualDescent = .M := by cases b <;> decide
  rw [selections_bd h (bd_orthogonal (b := b) rfl) (.inl rfl),
    selection_cm h.tail hm (.inr rfl),primitive_zero_cm h.tail hm,and_iff_right (hq.strict_bd h)]
  cases b <;> simp [bdLabel,RootType.dualDescent]

end DualPart
