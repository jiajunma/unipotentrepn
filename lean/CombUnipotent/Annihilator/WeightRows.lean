import CombUnipotent.Annihilator.Tally

/-!
# Separation and the full stabilizer sum for projected tensor actions
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {J : Type} {M : J → Fibre D.U}

namespace Points
variable {lam : B.Weight} {q : Q.Q} {s : Finset Q.Q} (h : Points lam q s)

theorem exists_points (Q : R.Lattice) (lam : B.Weight) (q : Q.Q) [Finite R.weyl] :
    ∃ s : Finset Q.Q, Points lam q s := by
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  exact ⟨Finset.univ.image (fun g ↦ (Q.action lam).act g q),fun z ↦ by simp⟩

include h in
theorem mem (g : Q.stabilizer lam) : (Q.action lam).act g q ∈ s :=
  (h _).mpr ⟨g,rfl⟩

def index (g : Q.stabilizer lam) : s := ⟨_,h.mem g⟩

include h in
theorem separated [Fintype R.weyl] {p : Q.Q} (sep : (Q.weights lam).Separates q p)
    (z t : s) : p - t.val ∈ (Q.weights lam).orbit (p - z.val) ↔ t = z := by
  constructor
  · intro e
    simp only [Weights.orbit,Finset.mem_image] at e
    obtain ⟨w,_,hw⟩ := e
    obtain ⟨u,hu⟩ := (h _).mp z.prop
    obtain ⟨v,hv⟩ := (h _).mp t.prop
    apply Subtype.ext
    rw [← hv,← hu]
    exact (sep u v w (by rw [hu,hv,← neg_sub p,map_neg,hw,neg_sub])).symm
  · intro e
    subst t
    exact (Q.weights lam).self _

include h in
/-- Evaluate a virtual orbit character at the selected weight. -/
theorem separate_rows [Fintype R.weyl] (ho : OrbitCharacters T) {p : Q.Q}
    (sep : (Q.weights lam).Separates q p) :
    SeparatingRows (fun f (z : s) ↦ ((T.weights f).count (p-z.val) : ℂ)) := by
  intro z
  obtain ⟨n,F,a,ha⟩ := ho (p-z.val)
  let U := (Q.weights lam).orbit (p-z.val)
  have hu := ha U (fun t ↦ by
    simp only [U,Weights.orbit,Finset.mem_image,Finset.mem_univ,true_and]
    rfl)
  refine ⟨n,F,a,fun t ↦ ?_⟩
  have hv := congrArg ((irrBasis Q.Q).coord (p - t.val)) hu
  simp only [map_sum,map_smul,smul_eq_mul,weightSum_coord] at hv
  change ∑ i, a i * ((T.weights (F i)).count (p - t.val) : ℂ) = _
  rw [hv]
  simp [Basis.coord_apply,Finsupp.single_apply,show p - t.val ∈ U ↔ t = z from h.separated sep z t]

end Points

namespace Tensors
variable (T : Tensors Q) (lam : B.Weight) (p q : Q.Q)

theorem count_translate (f : T.F) (u : Q.stabilizer lam) :
    (T.weights f).count ((Q.action lam).act u⁻¹ p - q) =
      (T.weights f).count (p - (Q.action lam).act u q) := by
  have hi : Function.Injective (Q.linear u.val) :=
    fun _ _ e ↦ Subtype.ext (u.val.val.injective (congrArg Subtype.val e))
  have hm := Multiset.count_map_eq_count' (Q.linear u.val) (T.weights f) hi
    ((Q.action lam).act u⁻¹ p - q)
  rw [T.invariantCharacters u.val f] at hm
  have he : Q.linear u.val ((Q.action lam).act u⁻¹ p - q) =
      p - (Q.action lam).act u q := by
    change (Q.action lam).linear u _ = _
    rw [Weights.move,← (Q.action lam).mul,mul_inv_cancel,(Q.action lam).one]
  rwa [he,eq_comm] at hm

end Tensors

namespace Products
variable (U : Products T M) (c : Central R) (lam : B.Weight)

/-- Sum over all Weyl elements in the coset stabilizer, including the
whole isotropy of the input. Regularity is only imposed at the output. -/
theorem project_tensor [Fintype (Q.stabilizer lam)] (hg : RootGeometry R)
    (ho : CentreOrbits R) (live : ∀ j, Nontrivial (M j).V) (q p : Q.Q)
    (hp : R.RegularWeight (lam+p.val)) (f : T.F)
    (x : Coh (U.system c.χ lam)) :
    project M (c.χ (lam+p.val)) (U.tensor f (x.val q)) =
      ∑ g : Q.stabilizer lam, ((T.weights f).count (p-(Q.action lam).act g q) : ℂ) •
        x.val ((Q.action lam).act g⁻¹ p) := by
  let π := project M (c.χ (lam+p.val))
  let a := fun g : Q.stabilizer lam ↦ (Q.action lam).act g⁻¹ p - q
  have hinj : Function.Injective a := fun _ _ e ↦ inv_injective
    (Q.free lam hg hp (sub_left_inj.mp e))
  have hz (β : Q.Q) (he : ∀ g, β ≠ a g) : π (x.val (q+β)) = 0 := by
    apply project_kill _ _ live _ _ (x.prop.1 _)
    intro e
    obtain ⟨g,hg⟩ := (Q.shift_iff lam c ho p (q+β)).mp e
    exact he g⁻¹ (by simp [a,hg])
  have ht : U.tensor f (x.val q) = ((T.weights f).map (fun β ↦ x.val (q+β))).sum :=
    x.prop.2 f q
  rw [ht,map_multiset_sum,Multiset.map_map]
  change ((T.weights f).map (fun β ↦ π (x.val (q+β)))).sum = _
  rw [sum_hits _ a hinj _ hz]
  apply Finset.sum_congr rfl
  intro g _
  change (↑((T.weights f).count (a g)) : ℂ) • π (x.val (q+a g)) = _
  rw [show q+a g = (Q.action lam).act g⁻¹ p from add_sub_cancel _ _,
    T.count_translate lam p q f g]
  congr 1
  apply project_keep
  rw [(Q.shift_iff lam c ho p _).mpr ⟨g⁻¹,rfl⟩]
  exact x.prop.1 _

end Products
end BMSZ.Counting.Continuation.AV
