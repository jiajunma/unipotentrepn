import CombUnipotent.AC.ReesMembership
import CombUnipotent.AC.ReesStabilization

/-! # Generation of a compact block on a punctured axis -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Punctured
open Module BMSZ.AC

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Parts of the ambient module with finite coefficient multiplicities
can be used separately. No global Noetherian hypothesis on M is needed. -/
def Covers (s t : R) (A : Submodule R M) : Prop :=
  ∀ x : M, ∃ B : Submodule R M, x ∈ B ∧ IsNoetherian R B ∧
    ∀ y ∈ B, ∃ (n : ℕ) (z : M), z ∈ B ∧ s ^ n • y - t • z ∈ A

variable {s t : R} {A B L : Submodule R M}

theorem Covers.enlarge (h : Covers s t A) (ha : A ≤ L) : Covers s t L := by
  intro x
  obtain ⟨B,hx,hf,hb⟩ := h x
  refine ⟨B,hx,hf,fun y hy ↦ ?_⟩
  obtain ⟨n,z,hz,e⟩ := hb y hy
  exact ⟨n,z,hz,ha e⟩

theorem Covers.power (h : Covers s t L) (x : M) :
    ∃ (n : ℕ) (z : M), s ^ n • x - t • z ∈ L := by
  obtain ⟨B,hx,_,hb⟩ := h x
  obtain ⟨n,z,_,hz⟩ := hb x hx
  exact ⟨n,z,hz⟩

theorem lift_power (h : ∀ y ∈ B, ∃ (n : ℕ) (z : M), z ∈ B ∧ s ^ n • y - t • z ∈ L)
    {x : M} (hx : x ∈ B) (k : ℕ) :
    ∃ (n : ℕ) (z : M), z ∈ B ∧ s ^ n • x - t ^ k • z ∈ L := by
  induction k with
  | zero =>
    refine ⟨0,x,hx,?_⟩
    rw [pow_zero,pow_zero,one_smul,sub_self]
    exact L.zero_mem
  | succ k ih =>
    obtain ⟨n,y,hy,hn⟩ := ih
    obtain ⟨m,z,hz,hm⟩ := h y hy
    refine ⟨m+n,z,hz,?_⟩
    have ha := L.add_mem (L.smul_mem (s ^ m) hn) (L.smul_mem (t ^ k) hm)
    rw [smul_sub,smul_sub,smul_comm (s ^ m) (t ^ k),sub_add_sub_cancel] at ha
    rw [pow_add,mul_smul,pow_succ,mul_smul]
    exact ha

/-- Where multiplication by t on the quotient is onto after inverting s,
it has zero kernel there. The stabilizing power may depend on the block. -/
theorem Covers.cancel (h : Covers s t L) {x : M} (hx : t • x ∈ L) :
    ∃ n : ℕ, s ^ n • x ∈ L := by
  obtain ⟨B,hxB,hN,hb⟩ := h x
  let U := L.comap B.subtype
  let f := algebraMap R (End R B) t
  have hc : ∀ y ∈ U, f y ∈ U := fun _ hy ↦ U.smul_mem t hy
  obtain ⟨k,_,he⟩ := Rees.preimages_full f U (Rees.preimages_mono f U hc)
  obtain ⟨n,z,hz,hn⟩ := lift_power hb hxB k
  have h₁ : t ^ (k+1) • z ∈ L := by
    have hs := L.smul_mem t hn
    rw [smul_sub,smul_comm t (s ^ n),← mul_smul t (t ^ k),← pow_succ'] at hs
    exact (L.sub_mem_iff_right (L.smul_mem _ hx)).mp hs
  have hf (j : ℕ) : (⟨z,hz⟩ : B) ∈ U.comap (f ^ j) ↔ t ^ j • z ∈ L := by
    rw [Submodule.mem_comap,show f ^ j = algebraMap R (End R B) (t ^ j)
      from (map_pow _ _ _).symm]
    rfl
  have h₂ := (hf (k+1)).mpr h₁
  rw [he] at h₂
  exact ⟨n,(L.sub_mem_iff_left ((hf k).mp h₂)).mp hn⟩

end BMSZ.Theory.LeviExtension.Punctured
