import CombUnipotent.CountingProof.BlockSignsOrbit

/-! # Ordering the GL coordinate strings as in Counting, page 62 -/

noncomputable section
namespace BMSZ.Counting.BlockSigns
variable {J : Type*} [Fintype J] {n : J → ℕ} {N : ℕ}

private def relabel (n : J → ℕ) {K : Type*} (p : K ≃ J) :
    Coords (n ∘ p) ≃ Coords n := Equiv.sigmaCongr p fun _ ↦ Equiv.refl _

private def pack (n : J → ℕ) : Coords n ≃ Fin (∑ j, n j) :=
  let p := (Fintype.equivFin J).symm
  (relabel n p).symm.trans (finSigmaFinEquiv.trans (finCongr (Equiv.sum_comp p n)))

private theorem pack_block (n : J → ℕ) (j : J) :
    ∃ a : ℕ, ∀ i : Fin (n j), (pack n ⟨j,i⟩).val = a + i.val := by
  let p := (Fintype.equivFin J).symm
  obtain ⟨k,rfl⟩ := p.surjective j
  refine ⟨∑ t : Fin k.val, (n ∘ p) (t.castLE k.isLt.le),?_⟩
  intro i
  have he : (relabel n p).symm ⟨p k,i⟩ = ⟨k,i⟩ :=
    (relabel n p).symm_apply_apply ⟨k,i⟩
  change (finSigmaFinEquiv ((relabel n p).symm ⟨p k,i⟩)).val = _
  rw [he,finSigmaFinEquiv_apply]

/-- The parameter ℓ of δℓ is the sum of the trivial block sizes. -/
def trivialRank (n : J → ℕ) (σ : J → Bool) : ℕ :=
  ∑ j : {j // σ j = false}, n j.val

/-- Number the coordinates by concatenating the trivial blocks followed
by the sign blocks, preserving the internal order of each string. -/
def arrange (h : ∑ j, n j = N) (σ : J → Bool) : Coords n ≃ Fin N :=
  let p := Equiv.sumCompl fun j ↦ σ j = false
  let left (j : {j // σ j = false}) := n j.val
  let right (j : {j // ¬σ j = false}) := n j.val
  let he := (Fintype.sum_subtype_add_sum_subtype (fun j ↦ σ j = false) n).trans h
  (relabel n p).symm.trans ((Equiv.sumSigmaDistrib (fun i ↦ Fin (n (p i)))).trans
    ((Equiv.sumCongr (pack left) (pack right)).trans
      (finSumFinEquiv.trans (finCongr he))))

private theorem arrange_left (h : ∑ j, n j = N) (σ : J → Bool)
    (j : {j // σ j = false}) (i : Fin (n j.val)) :
    (arrange h σ ⟨j.val,i⟩).val = (pack (fun k : {k // σ k = false} ↦ n k.val) ⟨j,i⟩).val := by
  let p := Equiv.sumCompl fun j ↦ σ j = false
  have he : (relabel n p).symm ⟨j.val,i⟩ = ⟨Sum.inl j,i⟩ :=
    (relabel n p).symm_apply_apply ⟨Sum.inl j,i⟩
  dsimp only [p] at he
  dsimp only [arrange, Equiv.trans_apply]
  rw [he]
  rfl

private theorem arrange_right (h : ∑ j, n j = N) (σ : J → Bool)
    (j : {j // ¬σ j = false}) (i : Fin (n j.val)) :
    (arrange h σ ⟨j.val,i⟩).val = trivialRank n σ +
      (pack (fun k : {k // ¬σ k = false} ↦ n k.val) ⟨j,i⟩).val := by
  let p := Equiv.sumCompl fun j ↦ σ j = false
  have he : (relabel n p).symm ⟨j.val,i⟩ = ⟨Sum.inr j,i⟩ :=
    (relabel n p).symm_apply_apply ⟨Sum.inr j,i⟩
  dsimp only [p] at he
  dsimp only [arrange, Equiv.trans_apply]
  rw [he]
  rfl

theorem arrange_δ (h : ∑ j, n j = N) (σ : J → Bool) (a : Fin N) :
    (parameter σ (arrange h σ)).δ a = decide (trivialRank n σ ≤ a.val) := by
  obtain ⟨⟨j,i⟩,rfl⟩ := (arrange h σ).surjective a
  rw [parameter_δ]
  change σ j = _
  by_cases he : σ j = false
  · rw [arrange_left h σ ⟨j,he⟩, he, eq_comm, decide_eq_false_iff_not]
    exact not_le_of_gt (Fin.isLt _)
  · rw [arrange_right h σ ⟨j,he⟩, Bool.eq_true_of_not_eq_false he, eq_comm, decide_eq_true_eq]
    exact Nat.le_add_right _ _

theorem arrange_ν (h : ∑ j, n j = N) (σ : J → Bool) (j : J) :
    ∃ a : ℕ, ∀ i : Fin (n j),
      (arrange h σ ⟨j,i⟩).val = a + i.val ∧
      (parameter σ (arrange h σ)).ν (arrange h σ ⟨j,i⟩) =
        ((n j : ℂ) - 1 - 2 * (i.val : ℂ)) / 2 := by
  by_cases he : σ j = false
  · obtain ⟨a,ha⟩ := pack_block (fun k : {k // σ k = false} ↦ n k.val) ⟨j,he⟩
    exact ⟨a,fun i ↦ ⟨(arrange_left h σ ⟨j,he⟩ i).trans (ha i),parameter_ν _ _⟩⟩
  · obtain ⟨a,ha⟩ := pack_block (fun k : {k // ¬σ k = false} ↦ n k.val) ⟨j,he⟩
    refine ⟨trivialRank n σ + a,fun i ↦ ⟨?_,parameter_ν _ _⟩⟩
    rw [arrange_right h σ ⟨j,he⟩,ha i,Nat.add_assoc]

end BMSZ.Counting.BlockSigns
