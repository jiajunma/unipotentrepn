import CombUnipotent.Specht.DoubleMatrix

/-! # The row stabilizer fixes at most one line, in the positive exchange space -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

/-- The frame entries depend only on the row of each letter. -/
def rowFixed : Submodule ℂ (Fibre t) where
  carrier := {F | ∀ s w, (∀ a, row t (s a) = row t (w a)) → F.val s = F.val w}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' {_ _} hx hy := fun s w h ↦ congrArg₂ (· + ·) (hx s w h) (hy s w h)
  smul_mem' c _ hx := fun s w h ↦ congrArg (c • ·) (hx s w h)

variable {t} (M : Metric (spechtRep t)) {F : Fibre t}

theorem no_collision (hf : F ∈ rowFixed t) {s : Frames n} (hn : coeff M s F ≠ 0) :
    Function.Injective (painted t s) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  obtain ⟨hh,rfl⟩ := Prod.mk.inj he
  obtain ⟨hr,hc⟩ := Prod.mk.inj hh
  by_cases hij : i = j
  · rw [hij]
  exfalso
  let p : columnGroup t := ⟨Equiv.swap i j,by
    intro z
    by_cases h : z = i
    · subst z; rw [Equiv.swap_apply_left]; exact hc.symm
    by_cases hj : z = j
    · subst z; rw [Equiv.swap_apply_right]; exact hc
    rw [Equiv.swap_apply_of_ne_of_ne h hj]⟩
  have hs : signC p.val = -1 := by simp [p,signC_def,Perm.sign_swap hij]
  have hp (z : Fin n) : row t (s (p.val z,b)) = row t (s (z,b)) := by
    by_cases h : z = i
    · subst z; simp [p,hr]
    by_cases hj : z = j
    · subst z; simp [p,hr]
    change row t (s (Equiv.swap i j z,b)) = _
    rw [Equiv.swap_apply_of_ne_of_ne h hj]
  have hq (u v : columnGroup t) (h : ∀ a, row t ((s * both u.val v.val) a) = row t (s a))
      (hd : signC u.val * signC v.val = -1) : False := by
    have he : coeff M (s * both u.val v.val) F = coeff M s F :=
      congrArg (fun A ↦ M.B (A (generator t)) (generator t)) (hf _ _ h)
    rw [coeff_column,hd,neg_one_mul] at he
    exact hn (by linear_combination (-1/2:ℂ) * he)
  cases b with
  | false =>
    apply hq p 1 _ (by simp [hs])
    rintro ⟨z,_|_⟩
    · exact hp z
    · rfl
  | true =>
    apply hq 1 p _ (by simp [hs])
    rintro ⟨z,_|_⟩
    · rfl
    · exact hp z

theorem detect (hf : F ∈ rowFixed t) (h : coeff M 1 F = 0) : F = 0 := by
  apply coeff_detect M
  intro s
  by_contra hn
  have hi := no_collision M hf hn
  obtain ⟨p,hp⟩ := recover t s hi false
  obtain ⟨q,hq⟩ := recover t s hi true
  have he : F.val s = F.val (1 * both p.val q.val) := by
    apply hf
    rintro ⟨i,_|_⟩
    · exact hp i
    · exact hq i
  have hh : coeff M s F = coeff M (1 * both p.val q.val) F :=
    congrArg (fun A ↦ M.B (A (generator t)) (generator t)) he
  rw [hh,coeff_column,h,mul_zero] at hn
  contradiction

local instance fibreGroup (t : Tableau n P) : AddCommGroup (Fibre t) :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem exchange_positive (hf : F ∈ rowFixed t) : F ∈ M.part 1 := by
  rw [M.mem_part,one_smul]
  apply sub_eq_zero.mp
  refine detect M (F := M.exchange F - F) ((rowFixed t).sub_mem ?_ hf) ?_
  · intro s w h
    rw [M.exchange_apply,M.exchange_apply,hf (s * swap _) (w * swap _) (fun a ↦ h (swap _ a))]
  · rw [map_sub,sub_eq_zero]
    change M.B ((M.exchange F).val 1 (generator t)) _ = _
    rw [M.exchange_apply,M.adj_eq,one_mul,hf (swap _) 1 (fun _ ↦ rfl),M.sym]
    rfl

end BMSZ.Counting.Diagonal
