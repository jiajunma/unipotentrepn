import CombUnipotent.Analysis.ThetaLowest
import CombUnipotent.Analysis.OpenCellCompactExtensionCoordinates

/-!
# Scalar derivatives on algebraic compact modules

Only scalar coefficients of the action are differentiated. This works for
subquotients without a topology, even for nonclosed submodules.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap OpenCell.Compact

variable {I K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {r : K →* Module.End ℂ X} {s : K →* Module.End ℂ Y}

def orbit (r : K →* Module.End ℂ X) (x : X) : Submodule ℂ X :=
  Submodule.span ℂ (Set.range fun k ↦ r k x)

theorem mem_orbit (r : K →* Module.End ℂ X) (k : K) (x : X) : r k x ∈ orbit r x :=
  Submodule.subset_span (Set.mem_range_self k)

theorem self_mem_orbit (r : K →* Module.End ℂ X) (x : X) : x ∈ orbit r x := by
  simpa using mem_orbit r 1 x

theorem orbit_stable (r : K →* Module.End ℂ X) (x : X) (k : K) :
    ∀ y ∈ orbit r x, r k y ∈ orbit r x := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    have h := mem_orbit r (k*g) x
    rw [map_mul] at h
    exact h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

def weakContinuous [TopologicalSpace K] (r : K →* Module.End ℂ X) : Prop :=
  ∀ (x : X) (L : Dual ℂ X), Continuous (fun k ↦ L (r k x))

def velocity (r : K →* Module.End ℂ X) (p : ℝ → K) (B : Module.End ℂ X) : Prop :=
  ∀ (x : X) (L : Dual ℂ X), HasDerivAt (fun t ↦ L (r (p t) x)) (L (B x)) 0

variable {p : ℝ → K} {A : Module.End ℂ X} {B : Module.End ℂ Y}

theorem velocity.stable (h : velocity r p A)
    {M : Submodule ℂ X} (hm : ∀ k x, x ∈ M → r k x ∈ M) (x : X) (hx : x ∈ M) :
    A x ∈ M := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  have he (t : ℝ) : L (r (p t) x) = 0 :=
    (M.mem_dualAnnihilator _).mp hL _ (hm _ _ hx)
  have hd := h x L
  simp only [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem velocity.intertwine (h : velocity r p A) (g : velocity s p B) (f : X →ₗ[ℂ] Y)
    (hf : ∀ k x, f (r k x) = s k (f x)) (x : X) : f (A x) = B (f x) := by
  suffices f (A x) - B (f x) ∈ (⊥ : Submodule ℂ Y) by simpa [sub_eq_zero] using this
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L _
  rw [map_sub,sub_eq_zero]
  have hd := h x (L.comp f)
  simp only [LinearMap.comp_apply,hf] at hd
  exact hd.unique (g _ _)

theorem velocity.scaled (h : velocity r p A) (a : ℝ) :
    velocity r (fun t ↦ p (a*t)) ((a:ℂ) • A) := by
  intro x L
  have hd := h x L
  have he := (hasDerivAt_id' (0:ℝ)).const_mul a
  rw [mul_one] at he
  have hm : HasDerivAt (fun t ↦ L (r (p t) x)) (L (A x)) (a*0) := by simpa
  simpa only [Function.comp_def,LinearMap.smul_apply,map_smul,Complex.real_smul,smul_eq_mul]
    using hm.scomp (0:ℝ) he

theorem velocity.full [TopologicalSpace K] (h : velocity r p A) (hp : Direction p)
    (x : X) (L : Dual ℂ X) (k : K) (t : ℝ) :
    HasDerivAt (fun u ↦ L (r (k*p u) x)) (L (r (k*p t) (A x))) t := by
  apply Extension.Direction.full (f := fun g ↦ L (r g x)) hp
    (g := fun g ↦ L (r g (A x))) _ k t
  intro g
  simp only [map_mul]
  exact h x (L.comp (r g))

variable [Fintype I] {b : I → Module.End ℂ X} {d : I → Module.End ℂ Y}

theorem laplace_map (f : X →ₗ[ℂ] Y) (hf : ∀ i x, f (b i x) = d i (f x)) (x : X) :
    f (laplace b x) = laplace d (f x) := by
  simp only [laplace_apply,map_neg,map_sum,hf]

theorem laplace_stable {M : Submodule ℂ X} (hm : ∀ i x, x ∈ M → b i x ∈ M)
    (x : X) (hx : x ∈ M) : laplace b x ∈ M := by
  rw [laplace_apply]
  exact M.neg_mem (M.sum_mem fun i _ ↦ hm i _ (hm i x hx))

theorem compact_piece {line : I → ℝ → K} (hv : ∀ i, velocity r (line i) (b i))
    (hf : ∀ x, FiniteDimensional ℂ (orbit r x))
    (hc : ∀ k, Commute (laplace b) (r k)) {z : ℂ} (hz : (laplace b).HasEigenvalue z) :
    hasPiece b z := by
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  let W := orbit r x
  have hw : Nontrivial W := ⟨⟨⟨x,self_mem_orbit r x⟩,0,fun e ↦ hn (congrArg Subtype.val e)⟩⟩
  have hs (i : I) := (hv i).stable (orbit_stable r x)
  have hm : W ≤ (laplace b).eigenspace z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [show laplace b (r k x) = r k (laplace b x) from DFunLike.congr_fun (hc k).eq x,
      Module.End.mem_eigenspace_iff.mp hx,map_smul]
  refine ⟨W,hf x,hw,hs,?_⟩
  ext y
  exact (laplace_map W.subtype (b := fun i ↦ (b i).restrict (hs i)) (d := b)
    (fun _ _ ↦ rfl) y).trans (Module.End.mem_eigenspace_iff.mp (hm y.prop))

theorem compact_eigenvalue [Nontrivial X] {line : I → ℝ → K}
    (hv : ∀ i, velocity r (line i) (b i)) (hf : ∀ x, FiniteDimensional ℂ (orbit r x)) :
    ∃ z : ℂ, (laplace b).HasEigenvalue z := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let W := orbit r x
  have : Nontrivial W := ⟨⟨⟨x,self_mem_orbit r x⟩,0,fun e ↦ hx (congrArg Subtype.val e)⟩⟩
  have : FiniteDimensional ℂ W := hf x
  have hs (i : I) := (hv i).stable (orbit_stable r x)
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue ((laplace b).restrict (laplace_stable hs))
  obtain ⟨y,hy,hn⟩ := hz.exists_hasEigenvector
  exact ⟨z,Module.End.hasEigenvalue_of_hasEigenvector (x := y.val)
    ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)),
      fun e ↦ hn (Subtype.ext e)⟩⟩

end BMSZ.Analysis.SectionTen.HarishChandra
