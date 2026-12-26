import CombUnipotent.Orbit.LeviDominance
import CombUnipotent.Orbit.RealShape

/-! # A canonical flag for a Levi with arbitrary nilpotent GL block -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace
open HalfFlag (ker_up intertwine_pow)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {U : Module.End ℂ W} {d : ℕ → ℕ}
  {P : Submodule ℂ V} {xs bs : DualPart}

def layer (T : Module.End ℂ V) (d : ℕ → ℕ) (i : ℕ) :=
  ker (T^i) ⊓ range (T^(i+d i))

def space (T : Module.End ℂ V) (d : ℕ → ℕ) : Submodule ℂ V := ⨆ i, layer T d i

theorem layer_le (T : Module.End ℂ V) (d : ℕ → ℕ) (i : ℕ) :
    layer T d i ≤ space T d := le_iSup _ _

theorem space_le (h : ∀ i, layer T d i ≤ P) : space T d ≤ P := iSup_le h

theorem null (ht : T ∈ C.g) (d : ℕ → ℕ) : C.Null (space T d) := by
  have hl : space T d ≤ HalfFlag.space T := by
    refine space_le fun i ↦ le_trans ?_ (le_iSup (HalfFlag.piece T) i)
    exact inf_le_inf_left _ (image_pow_le T (Nat.le_add_right _ _))
  exact fun _ hx _ hy ↦ HalfFlag.null ht _ (hl hx) _ (hl hy)

theorem functorial {f : V →ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x)) (d : ℕ → ℕ) :
    space T d ≤ (space U d).comap f := by
  refine space_le fun i x hx ↦ layer_le U d i ?_
  constructor
  · change (U^i) (f x) = 0
    rw [intertwine_pow hf,mem_ker.mp hx.1,map_zero]
  · obtain ⟨z,hz⟩ := hx.2
    exact ⟨f z,by rw [intertwine_pow hf,hz]⟩

theorem invariant (T : Module.End ℂ V) (d : ℕ → ℕ) : ∀ x ∈ space T d, T x ∈ space T d :=
  functorial (T := T) (U := T) (f := T) (fun _ ↦ rfl) d

theorem equivariant {f : V ≃ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x)) (d : ℕ → ℕ) :
    (space T d).map f.toLinearMap = space U d := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (functorial (f := f.toLinearMap) hf d)) ?_
  have hg : ∀ y, T (f.symm y) = f.symm (U y) := by
    intro y; apply f.injective; rw [← hf,f.apply_symm_apply,f.apply_symm_apply]
  exact fun y hy ↦ ⟨_,functorial (f := f.symm.toLinearMap) hg d hy,f.apply_symm_apply y⟩

theorem isotropic (ht : RealElement C T) (d : ℕ → ℕ) : Isotropic C (space T d) := by
  refine ⟨?_,null ht.skew d⟩
  change space T d ≤ (space T d).comap C.J
  refine space_le fun i x hx ↦ layer_le T d i ?_
  obtain ⟨z,hz⟩ := hx.2
  exact ⟨ht.stable_ker _ x hx.1,C.J z,by rw [ht.J_pow,hz]⟩

/-- At each level the lower pieces are killed by a fixed power,
and the remaining ones lie in a fixed image. -/
theorem separate (T : Module.End ℂ V) (hd : Monotone d) (i : ℕ) :
    space T d ≤ ker (T^i) ⊔ range (T^(i+1+d (i+1))) := by
  refine space_le fun j ↦ ?_
  rcases le_or_gt j i with h|h
  · exact le_sup_of_le_left (inf_le_left.trans (ker_up T h))
  · exact le_sup_of_le_right (inf_le_right.trans
      (image_pow_le T (Nat.add_le_add h (hd h))))

theorem next (T : Module.End ℂ V) (hd : Monotone d) (i : ℕ) :
    space T d ⊓ ker (T^(i+1)) = (space T d ⊓ ker (T^i)) ⊔ layer T d (i+1) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ (ker_up _ i.le_succ))
    (le_inf (layer_le _ _ _) inf_le_left))
  rintro x ⟨hx,hk⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (separate T hd i hx)
  have hz' : z ∈ layer T d (i+1) := ⟨(Submodule.add_mem_iff_right _
    (ker_up T i.le_succ hy)).mp hk,hz⟩
  exact Submodule.add_mem_sup ⟨(Submodule.add_mem_iff_left _ (layer_le T d _ hz')).mp hx,hy⟩ hz'

theorem overlap (T : Module.End ℂ V) (hd : Monotone d) (i : ℕ) :
    (space T d ⊓ ker (T^i)) ⊓ layer T d (i+1) = ker (T^i) ⊓ range (T^(i+1+d (i+1))) := by
  refine le_antisymm (inf_le_inf inf_le_right inf_le_right) ?_
  have hl := (inf_le_inf_left (ker (T^i))
    (image_pow_le T (Nat.add_le_add i.le_succ (hd i.le_succ)))).trans (layer_le T d i)
  exact le_inf (le_inf hl inf_le_left) (inf_le_inf_right _ (ker_up T i.le_succ))

end BMSZ.Orbit.Levi
