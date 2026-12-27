import CombUnipotent.Analysis.SphericalRootsGauss

/-! # Elementary generators suffice for the Iwasawa and Bruhat conclusions -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology Filter
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

def Stays (S : Set G) (g : G) :=
  Set.MapsTo (fun x ↦ g * x) (closure S) (closure S)

namespace Stays
variable {S : Set G} {a b : G}

omit [IsTopologicalGroup G] in
theorem one : Stays S 1 := fun _ hx ↦ by simpa only [one_mul] using hx

omit [IsTopologicalGroup G] in
theorem mul (ha : Stays S a) (hb : Stays S b) : Stays S (a*b) :=
  fun _ hx ↦ by simpa only [mul_assoc] using ha (hb hx)

theorem of_mem (h : ∀ x ∈ S, a*x ∈ closure S) : Stays S a := by
  have he : Set.MapsTo (fun x ↦ a*x) S (closure S) := fun x hx ↦ h x hx
  exact (he.closure (by fun_prop)).mono (Set.Subset.refl _) isClosed_closure.closure_subset

theorem inv_of_compact [SecondCountableTopology G] [CompactSpace K]
    (ha : Stays S a) (hk : a ∈ K) : Stays S a⁻¹ := by
  have hpow (i : ℕ) : Stays S (a^i) := by
    induction i with
    | zero => rw [pow_zero]; exact one
    | succ i ih => rw [pow_succ]; exact ih.mul ha
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨b,_,f,hf,ht⟩ := hc.tendsto_subseq (x := fun i ↦ a^i) (fun i ↦ K.pow_mem hk i)
  intro x hx
  have hn : Tendsto (fun i : ℕ ↦ i+1) atTop atTop := tendsto_add_atTop_nat 1
  have he := ((((ht.comp hn).mul ht.inv).mul_const a⁻¹).mul_const x)
  rw [mul_inv_cancel,one_mul] at he
  apply isClosed_closure.mem_of_tendsto he
  refine Eventually.of_forall (fun i ↦ ?_)
  change (a^(f (i+1)) * (a^(f i))⁻¹ * a⁻¹) * x ∈ closure S
  have hh : f i < f (i+1) := hf (Nat.lt_succ_self i)
  have hp : 1 ≤ f (i+1)-f i := by omega
  simpa only [pow_sub _ hp,pow_sub _ hh.le,pow_one] using hpow (f (i+1)-f i-1) hx

def stabilizer (S : Set G) : Subgroup G where
  carrier := {g | Stays S g ∧ Stays S g⁻¹}
  one_mem' := ⟨one,by rw [inv_one]; exact one⟩
  mul_mem' := by
    intro g l hg hl
    exact ⟨hg.1.mul hl.1,by rw [mul_inv_rev]; exact hl.2.mul hg.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

end Stays

def generators (C : Triangular.Chart B (w o)) (u : K) : Set G :=
  ((B : Set G) ∪ (compactPart C K : Set G)) ∪ Set.range (fun p : Pivot C u ↦ (p.root.w : G))

theorem stays_B (L : Subgroup G) {b : G} (hb : b ∈ B) : Stays (cell B L) b := by
  refine Stays.of_mem fun x hx ↦ subset_closure ?_
  simpa only [Subgroup.coe_one,mul_one] using cell_translate hx (⟨b,hb⟩ : B) 1

variable [T2Space G] {u : K} (h : Reverses C u)
  (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G))

theorem stays_M {m : G} (hm : m ∈ compactPart C K) :
    Stays (cell B (Weyl.canonical u h hn).L) m := by
  let W := Weyl.canonical u h hn
  have he : m ∈ W.L :=
    Set.mem_mul.mpr ⟨m,hm,1,W.N.one_mem,mul_one m⟩
  apply Stays.of_mem
  intro x hx
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hx
  have hc := Subgroup.le_normalizer_iff.mp hn m hm b b.property
  refine subset_closure ((cell_iff _ _ _).mpr
    ⟨⟨_,hc⟩,l*(⟨m,he⟩ : W.L)⁻¹,?_⟩)
  change m * b * m⁻¹ * ((↑(l*(⟨m,he⟩ : W.L)⁻¹) : G))⁻¹ = _
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

variable [CompactSpace K] [SecondCountableTopology G]

theorem generated_dense (hg : Dense (Subgroup.closure (generators C u) : Set G)) :
    Dense (cell B (Weyl.canonical u h hn).L) := by
  let L := (Weyl.canonical u h hn).L
  have hs : Subgroup.closure (generators C u) ≤ Stays.stabilizer (cell B L) := by
    apply (Subgroup.closure_le _).mpr
    rintro a ((ha|ha)|⟨p,rfl⟩)
    · exact ⟨stays_B L ha,stays_B L (B.inv_mem ha)⟩
    · exact ⟨stays_M h hn ha,stays_M h hn ((compactPart C K).inv_mem ha)⟩
    · have he : Stays (cell B L) (p.root.w : G) := Stays.of_mem fun _ hx ↦ p.move h hn hx
      exact ⟨he,he.inv_of_compact p.root.w.property⟩
  refine fun x ↦ closure_minimal ?_ isClosed_closure (hg x)
  intro y hy
  have he : Stays (cell B L) y := (hs hy).1
  simpa only [mul_one] using he (subset_closure (cell_unit B L))

theorem generated_big (Q : RawWord (Weyl.canonical u h hn).data)
    (hg : Dense (Subgroup.closure (generators C u) : Set G)) : Dense (bigCell C u) := by
  rw [h.image hn Q]
  have he := generated_dense h hn hg
  intro x
  have hf : Continuous (fun z : G ↦ z * (u : G)) := by fun_prop
  simpa only [inv_mul_cancel_right] using image_closure_subset_closure_image hf
    (Set.mem_image_of_mem _ (he (x*(u : G)⁻¹)))

def Presentation.generated {z : ℕ} (A : Model C K z)
    (Q : RawWord (Weyl.canonical u h hn).data)
    (hg : Dense (Subgroup.closure (generators C u) : Set G)) :
    Presentation R B K n z := ⟨o,C,A,u,h,hn,Q,generated_big h hn Q hg⟩

end BMSZ.Analysis.Positive.ClassicalRoots
