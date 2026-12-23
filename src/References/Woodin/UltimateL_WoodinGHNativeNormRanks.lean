import UltimateL_WoodinGHOrdinalTreeTrace

/-! Recover one simultaneous ordinal rank for a family of real norms inside
a transitive ZF submodel. Only the joined strict comparison is required
to belong to the submodel; the original ordinal labels can all be external.
This is the ranking step in the "within scales" argument immediately
following Theorem 6.1 in Steel's *The Derived Model Theorem*. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Internal comparison, external labels. `X` may be ω×B, with the row
function the first projection. The relations on different rows must not
be mixed; labels from different rows are never compared. -/
def GhRowNormComparison {η : Type} (X R : N.Domain) (H : M.Domain) (row : N.Domain → η) : Prop :=
  ∀ u v a b, N.mem u X → N.mem v X →
    Rd_entry_d (e.map u) a H → Rd_entry_d (e.map v) b H →
    (Rd_entry_d u v R ↔ row u = row v ∧ M.mem a b)

include Z in
private theorem outer_rank_min {B κ H : M.Domain} (nonempty : ∃ x, M.mem x B)
    (fn : ∀ x, M.mem x B → ∃ a, M.mem a κ ∧ Rd_entry_d x a H) :
    ∃ x a, M.mem x B ∧ Rd_entry_d x a H ∧
      ∀ y b, M.mem y B → Rd_entry_d y b H → M.mem b κ → ¬ M.mem b a := by
  obtainₛ C,read := ⟪j ∈ κ | ∃ x ∈ B, rd_entry0_sat_l(x,j,H)⟫
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨a,ha,xa⟩ := fn x hx
  obtain ⟨j,hj,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨a,(read a).mpr ⟨ha,x,hx,xa⟩⟩
  obtain ⟨_,y,hy,yj⟩ := (read j).mp hj
  exact ⟨y,j,hy,yj,fun z b hz zb hb => least b ((read b).mpr ⟨hb,z,hz,zb⟩)⟩

/-- A full-member inclusion pulls the actual joined comparison back to an
internally well-founded relation, even for externally ill-founded models. -/
theorem gh_native_norm_wf {η : Type} {X R : N.Domain} {H κ : M.Domain} {row : N.Domain → η}
    (fn : M.IsSetFunctionFromTo J H (e.map X) κ)
    (cmp : GhRowNormComparison e X R H row) : Wf_rel_d X R := by
  intro B sub ne
  obtain ⟨u,hu⟩ := ne
  obtain ⟨x,a,hx,xa,min⟩ := outer_rank_min Z ⟨e.map u,e.mem.mpr hu⟩
    (fun x hx => fn.2.2 x (by
      obtain ⟨v,hv,rfl⟩ := (e.full B x).mp hx
      exact e.mem.mpr (sub v hv)))
  obtain ⟨v,hv,rfl⟩ := (e.full B x).mp hx
  refine ⟨v,hv,fun s hs edge => ?_⟩
  obtain ⟨b,hb,sb⟩ := fn.2.2 (e.map s) (e.mem.mpr (sub s hs))
  exact min (e.map s) b (e.mem.mpr hs) sb hb
    ((cmp s v b a (sub s hs) (sub v hv) sb xa).mp edge).2

/-- One internally total ordinal graph reconstructs all coordinates
simultaneously. Within each row it preserves and reflects both equality
and strict comparison with the external norm. No external norm value,
rank function, sequence of row representatives, or choice principle
is imported into the smaller model. -/
theorem gh_native_norm_ranks {η : Type} {X R : N.Domain} {H κ : M.Domain} {row : N.Domain → η}
    (ord : M.IsOrdinal κ) (fn : M.IsSetFunctionFromTo J H (e.map X) κ)
    (cmp : GhRowNormComparison e X R H row) :
    ∃ θ G, N.IsOrdinal θ ∧ N.IsSetFunctionFromTo I G X θ ∧ N.IsSetSurjectiveOnto I G X θ ∧
      ∀ u v a b i j, row u = row v →
        Rd_entry_d (e.map u) a H → Rd_entry_d (e.map v) b H →
        Rd_entry_d u i G → Rd_entry_d v j G →
        ((a = b ↔ i = j) ∧ (M.mem a b ↔ N.mem i j)) := by
  obtain ⟨θ,G,ot,gn,onto,rk⟩ := wr_exists_l I W (gh_native_norm_wf Z e fn cmp)
  have lt {u v a b i j} (roweq : row u = row v)
      (ua : Rd_entry_d (e.map u) a H) (vb : Rd_entry_d (e.map v) b H)
      (ui : Rd_entry_d u i G) (vj : Rd_entry_d v j G) (h : M.mem a b) : N.mem i j :=
    ((rk.2.2 v j vj).2 i).mpr ⟨u,i,gn.input_mem_of_pairMember ui,
      (cmp u v a b (gn.input_mem_of_pairMember ui) (gn.input_mem_of_pairMember vj) ua vb).mpr ⟨roweq,h⟩,
      ui,.inl rfl⟩
  have eqv {u v a i j} (roweq : row u = row v)
      (ua : Rd_entry_d (e.map u) a H) (va : Rd_entry_d (e.map v) a H)
      (ui : Rd_entry_d u i G) (vj : Rd_entry_d v j G) : i = j := by
    have same s (hs : N.mem s X) : Rd_entry_d s u R ↔ Rd_entry_d s v R := by
      obtain ⟨c,_,sc⟩ := fn.2.2 (e.map s) (e.mem.mpr hs)
      rw [cmp s u c a hs (gn.input_mem_of_pairMember ui) sc ua,
          cmp s v c a hs (gn.input_mem_of_pairMember vj) sc va,roweq]
    apply W.1.eq_of_same_members
    intro k
    rw [(rk.2.2 u i ui).2 k,(rk.2.2 v j vj).2 k]
    exact ⟨fun ⟨s,l,hs,su,sl,kl⟩ => ⟨s,l,hs,(same s hs).mp su,sl,kl⟩,
      fun ⟨s,l,hs,sv,sl,kl⟩ => ⟨s,l,hs,(same s hs).mpr sv,sl,kl⟩⟩
  refine ⟨θ,G,ot,gn,onto,?_⟩
  intro u v a b i j same ua vb ui vj
  have no {s : N.Domain} : ¬ N.mem s s := KP.mem_irrefl_d (ZF.modelsKP W) s
  have no' {s : M.Domain} : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have bound := (ot.mem (gn.output_mem_of_pairMember vj)).transitive
  have bound' := (ord.mem (fn.output_mem_of_pairMember vb)).transitive
  rcases ord.compare_eq_l Z.1 (fn.output_mem_of_pairMember ua) (fn.output_mem_of_pairMember vb)
    with rfl | ab | ba
  · obtain rfl := eqv same ua vb ui vj
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨fun h => (no' h).elim,fun h => (no h).elim⟩⟩
  · have ij := lt same ua vb ui vj ab
    exact ⟨⟨fun h => (no' (h ▸ ab)).elim,fun h => (no (h ▸ ij)).elim⟩,⟨fun _ => ij,fun _ => ab⟩⟩
  · have ji := lt same.symm vb ua vj ui ba
    exact ⟨⟨fun h => (no' (h ▸ ba)).elim,fun h => (no (h ▸ ji)).elim⟩,
      ⟨fun ab => (no' (bound' a ab b ba)).elim,fun ij => (no (bound i ij j ji)).elim⟩⟩

#print axioms gh_native_norm_wf
#print axioms gh_native_norm_ranks
end UltimateL.Intro.RankMarker
