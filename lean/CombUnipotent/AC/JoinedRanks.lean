import CombUnipotent.AC.Join

/-! # All ranks on the four nonconstant lines for unequal transfers -/

noncomputable section
namespace BMSZ.AC.Rows
open LinearMap Module ClassicalSpace Orbit

namespace Join
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n m : ℕ} {o a b : Bool}
  (A : Block V o a n) (B : Block W o b m) (z : ℂ)

def high (a : Bool) (n : ℕ) : List ℕ := if a then [n+2,n+2] else [n+3]
def extra (b : Bool) (m : ℕ) : List ℕ := if b then [m] else []
def lengths (a b : Bool) (n m : ℕ) : List ℕ := r b m :: (extra b m ++ high a n)

theorem starts (hn : m ≤ n) (ha : a = false) :
    (change A B z ^ (n+2)) (0,B.f m) = (t B z * u A z) • (0,B.e 0) := by
  have he := partner_end A B z
  rw [A.same ha] at he
  rw [pow_succ', Module.End.mul_eq_comp, comp_apply, incoming A B z hn, map_smul, he, smul_smul]

theorem partner :
    (change A B z ^ (n+1)) (A.f n,0) = u A z • (0,B.e 0) := by
  have he := (partner_ladder A B z).bottom le_rfl
  rw [pow_succ', Module.End.mul_eq_comp, comp_apply, he, partner_end]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem high_ends (hn : m ≤ n) (hm : b = false → 0 < m) (hz : z ≠ 0)
    {S : V × W → Prop} (he : a = true → S (A.e 0,0)) (hc : S (0,B.e 0)) :
    Ends (change A B z) (high a n) S := by
  have hc' := bottom_untouched A B z hm
  let p := (B.P.B (B.f m)).comp (snd ℂ V W)
  cases a with
  | false =>
    apply Ends.cons p _ Ends.nil
    intro _
    refine ⟨(0,B.e 0), hc, ⟨hc', ?_⟩, B.other_ne⟩
    apply (Submodule.smul_mem_iff _ (mul_ne_zero (t_ne B z hz) (u_ne A z hz))).mp
    exact ⟨(0,B.f m), starts A B z hn rfl⟩
  | true =>
    let q := (A.P.B (A.f n)).comp (fst ℂ V W)
    apply Ends.cons q
    · intro _
      refine ⟨(A.e 0,0), he rfl, ⟨long_end A B z rfl, ?_⟩, A.other_ne⟩
      apply (Submodule.smul_mem_iff _ (t_ne B z hz)).mp
      exact ⟨(0,B.f m), incoming A B z hn⟩
    · apply Ends.cons p _ Ends.nil
      intro _
      refine ⟨(0,B.e 0), ⟨hc, map_zero (A.P.B (A.f n))⟩, ⟨hc', ?_⟩, B.other_ne⟩
      apply (Submodule.smul_mem_iff _ (u_ne A z hz)).mp
      exact ⟨(A.f n,0), partner A B z⟩

theorem remaining (hn : m ≤ n) (hm : b = false → 0 < m) (hz : z ≠ 0)
    {S : V × W → Prop} (he : a = true → S (A.e 0,0)) (hc : S (0,B.e 0))
    (hd : b = true → S (0,B.f 0)) :
    Ends (change A B z) (extra b m ++ high a n) S := by
  cases b with
  | false => exact high_ends A B z hn hm hz he hc
  | true =>
    apply Ends.cons ((B.P.B (B.e m)).comp (snd ℂ V W))
    · intro hk
      refine ⟨(0,B.f 0), hd rfl, ⟨short_end A B z hk, ?_⟩, B.peak_ne⟩
      exact ⟨(0,B.f (m-1)), (short_ladder A B z).bottom le_rfl⟩
    · exact high_ends A B z hn hm hz (fun h ↦ ⟨he h, map_zero (B.P.B (B.e m))⟩)
        ⟨hc, B.nullhi rfl 0 (by omega)⟩

/-- In the affected short chain use the linear combination whose two
terms have the same image at the bottom. The functional detecting its
long component vanishes on every other chosen end. -/
theorem profile (hn : m ≤ n) (hm : b = false → 0 < m) (hz : z ≠ 0) :
    Profile (change A B z) (lengths a b n m) := by
  apply Ends.profile
  · apply Ends.cons ((A.P.B (A.e n)).comp (fst ℂ V W))
    · intro hr
      refine ⟨_, trivial, corrected_end A B z hn hr, ?_⟩
      change A.P.B (A.e n) ((corrected A B z 0).1) ≠ 0
      simp [corrected, A.peak_ne]
    · exact remaining A B z hn hm hz
        (fun ha ↦ ⟨trivial,A.nullhi ha _ (by omega)⟩)
        ⟨trivial,map_zero (A.P.B (A.e n))⟩ (fun _ ↦ ⟨trivial,map_zero (A.P.B (A.e n))⟩)
  · rw [finrank_prod, A.dim, B.dim]
    cases a <;> cases b <;> simp [lengths,high,extra,r] at hm ⊢ <;> omega

end Join

/-- The long row or pair and the short row or pair admit a common
deformation. A short singleton must have length at least two. -/
theorem transfer_family (o a b : Bool) (n m : ℕ) (hn : m ≤ n)
    (ha : a = false → single o (n+1))
    (hb : b = false → single o (m+1)) (hm : b = false → 0 < m) :
    Family o ((Block.lengths a n : Multiset ℕ) + Block.lengths b m) (Join.lengths a b n m) := by
  obtain ⟨V, _, _, _, ⟨A⟩⟩ := block_exists o a n ha
  obtain ⟨W, _, _, _, ⟨B⟩⟩ := block_exists o b m hb
  exact ⟨V × W, inferInstance, inferInstance, inferInstance, Join.form A B,
    A.T.prodMap B.T, Join.dir A B, A.he, A.hd,
    skew_sum A.skew B.skew _ _, bridge_skew (Join.form A B) _ _,
    A.profile.sum B.profile, fun z hz ↦ Join.profile A B z hn hm hz⟩

end BMSZ.AC.Rows
