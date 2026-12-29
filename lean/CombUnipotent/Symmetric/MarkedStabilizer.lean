import CombUnipotent.Symmetric.MarkedInvolution

/-! # Stabilizers of the type A parameters in Counting 7.1–7.3 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Wreath SignedPerm OAI.Saxl
open scoped Classical

variable {n m z : ℕ} (x : Marked n) (u : Bool) (A : Inducer n)

/-- Both the image of the given embedding and the character on that image are prescribed. -/
structure Realizes : Prop where
  subgroup : A.incl.range = x.stab
  character (k : A.K) (h : A.incl k ∈ x.stab) : x.imSign u ⟨A.incl k, h⟩ = A.χ k

def paired (a : Matching.Pairing n) : Marked n where
  partner := a.val
  twice := Matching.twice a
  plus _ := false
  single _ h := by contradiction

theorem paired_stab (a : Matching.Pairing n) : (paired a).stab = Matching.wreath a := by
  ext g
  rw [mem_stab, Matching.mem_wreath, DFunLike.ext_iff]
  simp [paired]

theorem paired_restrict (a : Matching.Pairing n) (g : (paired a).stab) :
    (paired a).restrict u g = if u then 1 else g.val := by
  apply Equiv.ext
  intro i
  change (if a.val i = i ↔ u = true then g.val i else i) = _
  cases u <;> simp [a.prop.2 i]

theorem paired_realizes (t : ℕ) :
    (paired (Matching.standard (Matching.letters t))).Realizes u (Inducer.core t (!u)) := by
  constructor
  · rw [paired_stab]
    ext g
    exact ⟨by rintro ⟨k, rfl⟩; exact Matching.mem_standard _ k,
      Matching.inclusion_surjective _ g⟩
  · intro k h
    rw [imSign, MonoidHom.comp_apply, paired_restrict]
    cases u
    · exact Matching.inclusion_sign _ k
    · exact map_one signC

/-- Adjoin a set of single letters, all with the same mark. -/
def append (b : Bool) (e : Fin n ⊕ Fin z ≃ Fin m) : Marked m where
  partner := permBlock e (x.partner, 1)
  twice i := by
    obtain ⟨i|j, rfl⟩ := e.surjective i <;> simp [x.twice _]
  plus i := Sum.elim x.plus (fun _ ↦ b) (e.symm i)
  single i hi := by
    obtain ⟨i|j, rfl⟩ := e.surjective i
    · have h : x.plus i = true := by simpa using hi
      simp [x.single i h]
    · simp

variable (b : Bool) (e : Fin n ⊕ Fin z ≃ Fin m)

@[simp] theorem append_left (i : Fin n) :
    (x.append b e).partner (e (inl i)) = e (inl (x.partner i)) :=
  perm_left e (x.partner, 1) i

@[simp] theorem append_right (j : Fin z) :
    (x.append b e).partner (e (inr j)) = e (inr j) :=
  perm_right e (x.partner, 1) j

@[simp] theorem plus_left (i : Fin n) : (x.append b e).plus (e (inl i)) = x.plus i := by
  simp [append]

@[simp] theorem plus_right (j : Fin z) : (x.append b e).plus (e (inr j)) = b := by
  simp [append]

theorem block_mem (p : S n) (q : S z) :
    permBlock e (p, q) ∈ (x.append b e).stab ↔ p ∈ x.stab := by
  rw [mem_stab, mem_stab]
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨fun i ↦ by simpa using hp (e (inl i)), fun i ↦ by simpa using hc (e (inl i))⟩
  · rintro ⟨hp, hc⟩
    constructor <;> intro k <;> obtain ⟨i|j, rfl⟩ := e.surjective k <;> simp [hp, hc]

/-- When the mark is new, the last block is intrinsic to the parameter. -/
theorem append_color (h : ∀ i, x.partner i = i → x.plus i ≠ b) (i : Fin m) :
    coloring e i = true ↔
      (x.append b e).partner i = i ∧ (x.append b e).plus i = b := by
  obtain ⟨i|j, rfl⟩ := e.surjective i
  · simpa using h i
  · simp

theorem append_stab (h : ∀ i, x.partner i = i → x.plus i ≠ b) (g : S m) :
    g ∈ (x.append b e).stab ↔ ∃ p : S n, ∃ q : S z, p ∈ x.stab ∧ permBlock e (p, q) = g := by
  constructor
  · intro hg
    have hf : Fixes (coloring e) g := by
      intro i
      have hc : coloring e (g i) = true ↔ coloring e i = true := by
        rw [append_color x b e h, append_color x b e h,
          fixed_iff _ _ (g := g) (MulAction.mem_stabilizer_iff.mp hg), ((mem_stab _ _).mp hg).2]
      exact Bool.eq_iff_iff.mpr hc
    obtain ⟨⟨p, q⟩, he⟩ := (block_range e (permute g)).mpr hf
    have eq : permBlock e (p.π, q.π) = g :=
      (perm_block e (p, q)).symm.trans (congrArg SignedPerm.π he)
    exact ⟨p.π, q.π, (x.block_mem b e _ _).mp (eq.symm ▸ hg), eq⟩
  · rintro ⟨p, q, hp, rfl⟩
    exact (x.block_mem b e _ _).mpr hp

theorem restrict_block (p : x.stab) (q : S z) (h : permBlock e (p.val, q) ∈ (x.append b e).stab) :
    (x.append b e).restrict u ⟨permBlock e (p.val, q), h⟩ =
      permBlock e (x.restrict u p, if u then q else 1) := by
  apply Equiv.ext
  intro k
  change (x.append b e).part u _ k = _
  obtain ⟨i|j, rfl⟩ := e.surjective k
  · rw [perm_left]
    change _ = e (inl (x.part u p i))
    simp only [part, append_left, perm_left, e.apply_eq_iff_eq, Sum.inl.injEq]
    split <;> rfl
  · cases u <;> simp [part]

theorem Realizes.append (d : x.Realizes u A) (h : ∀ i, x.partner i = i → x.plus i ≠ b) :
    (x.append b e).Realizes u (A.add u e) := by
  constructor
  · ext g
    rw [append_stab x b e h]
    constructor
    · rintro ⟨⟨p, q⟩, rfl⟩
      exact ⟨A.incl p, q, by rw [← d.subgroup]; exact ⟨p, rfl⟩, rfl⟩
    · rintro ⟨p, q, hp, rfl⟩
      rw [← d.subgroup] at hp
      obtain ⟨a, rfl⟩ := hp
      exact ⟨(a, q), rfl⟩
  · rintro ⟨p, q⟩ hg
    have hp : A.incl p ∈ x.stab := by rw [← d.subgroup]; exact ⟨p, rfl⟩
    change permBlock e (A.incl p, q) ∈ (x.append b e).stab at hg
    change signC ((x.append b e).restrict u ⟨permBlock e (A.incl p, q), hg⟩) =
      A.χ p * ordinary u q
    rw [restrict_block x u b e ⟨A.incl p, hp⟩ q hg, ← d.character p hp]
    change ordinary true (permBlock e _) = signC (x.restrict u ⟨A.incl p, hp⟩) * _
    rw [ordinary_pair]
    cases u <;> simp [ordinary]

end BMSZ.Counting.Symmetric.Marked
