import CombUnipotent.Homogeneous.ActionCocycle
import CombUnipotent.Homogeneous.RegularMatrix

/-! # Translating a covariant polynomial frame to an arbitrary point -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

/-- The lift of a basis of sections over a principal open. The covariance
identity makes sense on the entire group, even at a singular matrix. -/
structure OpenBasis (B : CoordAlg ℂ G) (C : CoordAlg ℂ (G ⧸ U))
    (ρ : U →* Module.End ℂ (Vec n)) (y : G ⧸ U) where
  cut : C
  center : cut.val y ≠ 0
  matrix : Matrix (Fin n) (Fin n) B
  det : ∀ x : G, cut.val x ≠ 0 → matrix.det.val x ≠ 0
  covariant : ∀ x (u : U), LinearMap.toMatrix' (ρ u) * matrix.map (evalAt B (x*u.val)) =
    matrix.map (evalAt B x)

namespace OpenBasis

theorem exists_somewhere (q : QuotientCoords U C (symbols r))
    (h : PolynomialAction (symbols (fun u : U ↦ r u.val)) ρ) :
    ∃ y, Nonempty (OpenBasis (symbols r) C ρ y) := by
  obtain ⟨D,hD,hr⟩ := action_cocycle q.group h
  obtain ⟨p,hp⟩ := has_component (liftRing C QuotientGroup.mk)
  obtain ⟨a,_,M,hM,hd,x,hx⟩ := q.frame hD p hp
  obtain ⟨b,hb⟩ := lift_mem.mp a.property
  refine ⟨(x : G ⧸ U),⟨⟨b,by rwa [hb],M,fun z hz ↦ hd z (by rwa [← hb]),?_⟩⟩⟩
  intro z u
  rw [← hr z u]
  exact hM z _ (by rw [inv_mul_cancel_left]; exact u.property)

variable {y : G ⧸ U}

/-- Translate a single open, retaining the polynomial matrix on all lifts. -/
def translate (q : QuotientCoords U C B) (b : OpenBasis B C ρ y) (z : G ⧸ U) :
    OpenBasis B C ρ z := by
  let k := representative y * (representative z)⁻¹
  have hk : k • z = y := by
    calc
      k • z = k • (QuotientGroup.mk (representative z) : G ⧸ U) := by rw [coset_rep]
      _ = y := by rw [coset_smul]; simp [k,coset_rep]
  have hc : (fun t ↦ b.cut.val (k • t)) ∈ C := by
    obtain ⟨c,hc⟩ := lift_mem.mp (q.left k (lift_pull C _ b.cut.property))
    suffices c.val = (fun t ↦ b.cut.val (k • t)) from this ▸ c.property
    funext t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
    exact hc x
  let f := (q.group.left k).toAlgHom
  refine ⟨⟨_,hc⟩,?_,f.mapMatrix b.matrix,?_,?_⟩
  · change b.cut.val (k • z) ≠ 0
    rw [hk]
    exact b.center
  · intro x hx
    rw [← AlgHom.map_det]
    exact b.det (k*x) hx
  intro x u
  have he := b.covariant (k*x) u
  rw [mul_assoc] at he
  exact he

theorem exists_at (q : QuotientCoords U C (symbols r))
    (h : PolynomialAction (symbols (fun u : U ↦ r u.val)) ρ) (z : G ⧸ U) :
    Nonempty (OpenBasis (symbols r) C ρ z) := by
  obtain ⟨y,⟨b⟩⟩ := exists_somewhere q h
  exact ⟨translate q b z⟩

end OpenBasis

end BMSZ.Homogeneous
