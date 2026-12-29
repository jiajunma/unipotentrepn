import CombUnipotent.Analysis.IntegralCompareBounds
import CombUnipotent.Analysis.IntegralCompareGraded

/-!
# Two filtrations of the same algebraic module

The comparison filtration in Section Ten makes sense without the topological
and compact group structures. Only the graded module on the source of a
comparison has to be finitely generated to obtain a uniform shift.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Layers
open scoped Classical

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {F G : Layers V X} {H : Layers V Y}

/-- Inclusion of the exhaustions, without a uniform shift. -/
def Covered (F G : Layers V X) : Prop :=
  ∀ n x, x ∈ F.space n → ∃ m, x ∈ G.space m

theorem Covered.fits (h : Covered F G) (z : F.sections) : ∃ k, Fits z G k := by
  obtain ⟨N,hN⟩ := z.prop.2
  choose m hm using fun n ↦ h n _ (z.prop.1 n)
  let k := (Finset.range N).sup m
  refine ⟨(k : ℤ),fun j ↦ ?_⟩
  rcases le_or_gt j 0 with hj | hj
  · rw [readZ_zero _ hj]
    exact Submodule.zero_mem _
  unfold readZ Layers.level
  rcases lt_or_ge j.toNat N with hn | hn
  · have hle : m j.toNat ≤ k := Finset.le_sup (f := m) (Finset.mem_range.mpr hn)
    exact G.mono (by omega : m j.toNat ≤ (j+k).toNat) (hm j.toNat)
  · rw [hN _ hn]
    exact Submodule.zero_mem _

theorem Covered.full (h : Covered F G) (ha : F.act = G.act) [Module.Finite (Poly V) F.Gr] :
    ∃ k, F.compare G ha k = ⊤ := by
  have hall : ⨆ k, F.compare G ha k = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    obtain ⟨k,hk⟩ := h.fits z
    exact Submodule.mem_iSup_of_mem k ((mem_compare ha).mpr (related_some.mpr ⟨z,rfl,hk⟩))
  have hc : IsCompactElement (⊤ : Submodule (Poly V) F.Gr) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  have hd : DirectedOn (· ≤ ·) (Set.range (F.compare G ha)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨_,⟨max a b,rfl⟩,compare_mono ha (le_max_left _ _),compare_mono ha (le_max_right _ _)⟩
  obtain ⟨_,⟨k,rfl⟩,hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    _ (Set.range_nonempty _) hd hall.ge
  exact ⟨k,top_unique hle⟩

/-- A polynomial killing one graded module lowers the comparison filtration by
one. Finite generation bounds that filtration at both ends. -/
theorem radical_comparison (ha : F.act = G.act) (h : Covered F G) (g : Covered G F)
    [Module.Finite (Poly V) F.Gr] [Module.Finite (Poly V) G.Gr]
    (p : Poly V) (hp : ∀ y : G.Gr, p • y = 0) :
    ∃ m : ℕ, ∀ z : F.Gr, p ^ m • z = 0 := by
  obtain ⟨k,hk⟩ := h.full ha
  obtain ⟨l,hl⟩ := g.full ha.symm
  have step (n : ℕ) (z : F.Gr) : p ^ n • z ∈ F.compare G ha (k-n) := by
    induction n with
    | zero => rw [Nat.cast_zero,sub_zero,hk]; exact Submodule.mem_top
    | succ n ih =>
      obtain ⟨y,hy⟩ := (mem_compare ha).mp ih
      have he := hy.poly ha p
      rw [hp] at he
      rw [pow_succ',mul_smul,Nat.cast_succ,← sub_sub]
      exact (related_kernel ha).mp he
  let m := (k+l+1).toNat
  have hm : k-(m:ℤ) ≤ -l-1 := by unfold m; omega
  refine ⟨m,fun z ↦ ?_⟩
  exact (compare_bottom hl).le ((compare_mono ha hm) (step m z))

/-- A filtered linear map can commute with the operators only up to a
degree-zero term. On symbols this suffices for polynomial linearity. -/
structure LowerMap (F : Layers V X) (H : Layers V Y) where
  p : X →ₗ[ℂ] Y
  level (n x) : x ∈ F.space n → p x ∈ H.space n
  lower (a n x) : x ∈ F.space n → p (F.act a x) - H.act a (p x) ∈ H.space n

namespace LowerMap
variable (f : LowerMap F H)

def sections : F.sections →ₗ[ℂ] H.sections where
  toFun z := ⟨fun n ↦ f.p (z.val n), by
    obtain ⟨N,hN⟩ := z.prop.2
    exact ⟨fun n ↦ f.level _ _ (z.prop.1 n),N,fun n hn ↦ by simp only [hN _ hn,map_zero]⟩⟩
  map_add' z w := Subtype.ext (funext fun n ↦ map_add f.p (z.val n) (w.val n))
  map_smul' c z := Subtype.ext (funext fun n ↦ map_smul f.p c (z.val n))

def linear : F.Gr →ₗ[ℂ] H.Gr :=
  F.lower.mapQ H.lower f.sections (fun _ hz n ↦ f.level n _ (hz n))

theorem symbols (a : Coordinate V) (z : F.Gr) :
    f.linear (F.symbol a z) = H.symbol a (f.linear z) := by
  obtain ⟨w,rfl⟩ := F.lower.mkQ_surjective z
  change H.lower.mkQ (f.sections (F.shift a w)) = H.lower.mkQ (H.shift a (f.sections w))
  exact (Submodule.Quotient.eq _).mpr (fun n ↦ f.lower a n _ (w.prop.1 n))

def induced : F.Gr →ₗ[Poly V] H.Gr where
  toFun := f.linear
  map_add' := map_add f.linear
  map_smul' _ _ := Symbol.intertwine F.symbol F.commute H.symbol H.commute f.linear f.symbols _ _

variable {ι : Type} (q : ι → LowerMap F H)

/-- Filtration by the intersection of coordinate conditions. -/
def joint : F.Gr →ₗ[Poly V] (ι → H.Gr) := LinearMap.pi fun i ↦ (q i).induced

theorem joint_injective (h : ∀ n x, x ∈ F.space (n+1) →
    (∀ i, (q i).p x ∈ H.space n) → x ∈ F.space n) :
    Function.Injective (joint q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨w,rfl⟩ := F.lower.mkQ_surjective z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  apply h n _ (w.prop.1 (n+1))
  intro i
  have he : H.lower.mkQ ((q i).sections w) = 0 := congrFun hz i
  exact (show (q i).sections w ∈ H.lower from (Submodule.Quotient.mk_eq_zero _).mp he) n

end LowerMap
end BMSZ.Counting.Continuation.AV
