import UltimateL_WoodinGHHullRead
import UltimateL_WoodinGHRootEdgesOnly
import UltimateL_WoodinGHThinCount
import UltimateL_WoodinGHReadyHullTraceBound

/-! A single elementary collapse is anchored at both objects of the
original table. The edge calculation on its transitive support then has
both exact signs. No assertion that the range anchoring is HC-definable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w A B D T d t X j : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

private set_predicate GhAnchoredEdge / ghAnchoredEdge_m (D T p q) in M :=
  ⟪∃ y ∈ T, ∃ x ∈ y, rd_entry0_sat_l(p,x,D) ∧ rd_entry0_sat_l(q,y,D)⟫

private theorem gh_edge_bounded {n} (D T p q : Term n) :
    (ghAnchoredEdge_m D T p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

private theorem gh_edge_eq {D T p q : M.Domain} :
    GhAnchoredEdge D T p q ↔ GhEdgesInto (M:=M) D T p q :=
  ⟨fun ⟨y,yt,x,xy,px,qy⟩ => ⟨x,y,px,qy,xy,yt⟩,
   fun ⟨x,y,px,qy,xy,yt⟩ => ⟨y,yt,x,xy,px,qy⟩⟩

include Z in
private theorem gh_edge_read {U : M.Domain} (tr : M.TransitiveSet U)
    (ne : Nonempty {z // M.mem z U}) (e : Env (rt_model_l U ne) 4) :
    Formula.satisfies e (ghAnchoredEdge_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ↔
      GhEdgesInto (M:=M) (e.bound 0).val (e.bound 1).val (e.bound 2).val (e.bound 3).val := by
  rw [rt_model_delta_l tr ne (gh_edge_bounded ..)]
  exact (ghAnchoredEdge_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans gh_edge_eq

include hw in
theorem gh_edges_into_anchored_agree (tr : M.TransitiveSet X) (ax : M.MemberSubset A X)
    (h : GhHullMap Z w X A B j) (dx : M.mem D X) (tx : M.mem T X)
    (db : M.mem d B) (tb : M.mem t B) (dd : Rd_entry_d d D j) (tt : Rd_entry_d t T j)
    (p q : M.Domain) (pa : M.mem p A) (qa : M.mem q A) :
    GhEdgesInto (M:=M) d t p q ↔ GhEdgesInto (M:=M) D T p q := by
  let nb : Nonempty {z // M.mem z B} := ⟨⟨d,db⟩⟩
  let nx : Nonempty {z // M.mem z X} := ⟨⟨D,dx⟩⟩
  let e : Env (rt_model_l B nb) 4 := ⟨Fin.cases ⟨d,db⟩ (Fin.cases ⟨t,tb⟩
    (Fin.cases ⟨p,h.2.2.1 p pa⟩ (fun _ => ⟨q,h.2.2.1 q qa⟩))),fun _ => ⟨d,db⟩⟩
  let v : Env (rt_model_l X nx) 4 := ⟨Fin.cases ⟨D,dx⟩ (Fin.cases ⟨T,tx⟩
    (Fin.cases ⟨p,ax p pa⟩ (fun _ => ⟨q,ax q qa⟩))),fun _ => ⟨D,dx⟩⟩
  let φ : Formula 1 4 := ghAnchoredEdge_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : φ.FreeClosed := ghAnchoredEdge_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have law := gh_hull_agree Z hw h nb nx φ cl e v (Fin.cases dd (Fin.cases tt
    (Fin.cases (h.2.2.2.1 p pa) (fun _ => h.2.2.2.1 q qa))))
  exact (gh_edge_read Z h.1 nb e).symm.trans (law.trans (gh_edge_read Z tr nx v))

include hw dc in
set_option maxHeartbeats 2400000 in
theorem gh_edges_into_anchored_copy (ta : M.TransitiveSet A)
    (small : M.CardinalLessOrEqual J A w) (D T : M.Domain) :
    ∃ X B j d t, M.TransitiveSet X ∧ M.MemberSubset A X ∧
      M.mem D X ∧ M.mem T X ∧ GhHullMap Z w X A B j ∧ M.mem d B ∧ M.mem t B ∧
      Rd_entry_d d D j ∧ Rd_entry_d t T j ∧
      ∀ p q, M.mem p A → M.mem q A →
        (GhEdgesInto (M:=M) d t p q ↔ GhEdgesInto (M:=M) D T p q) := by
  obtainₛ P,ins := ⟪A ∪ {D}⟫
  obtainₛ Q,ins' := ⟪P ∪ {T}⟫
  obtain ⟨X,tr,qx,_⟩ := ZF.tc_exists_l J Z Q
  have sub := tr Q qx
  have aq : M.MemberSubset A Q := fun z za => (ins' z).mpr (.inl ((ins z).mpr (.inl za)))
  have dq := (ins' D).mpr (.inl ((ins D).mpr (.inr rfl)))
  have tq := (ins' T).mpr (.inr rfl)
  have ax : M.MemberSubset A X := fun z za => sub z (aq z za)
  obtain ⟨c,R,model,read⟩ := smdl_membership_l J Z ⟨T,sub T tq⟩
  obtain ⟨N,k,S,el,qn,⟨f,inj⟩,elem⟩ := gh_countable_elementary Z hw dc model
    ⟨T,tq⟩ sub (ZF.countable_insert_l J Z hw (ZF.countable_insert_l J Z hw small ins) ins')
  obtain ⟨B,F,j,e,U,tb,iso,bij,inv,mem,emb⟩ :=
    selem_collapse_l Z hw tr ⟨model,read⟩ el elem
  have an : M.MemberSubset A N := fun z za => qn z (aq z za)
  have fix (a) (ha : M.mem a A) : M.mem a B ∧ Rd_entry_d a a j := by
    obtain ⟨y,yb,ay⟩ := iso.function.2.1 a (an a ha)
    obtain rfl := mc_fixed_transitive_l (ZF.models_kpi_l Z) ta an ha
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tb ay)
    exact ⟨yb,(inv a a).mpr ay⟩
  have h : GhHullMap Z w X A B j := ⟨tb,ZF.exists_compositionInjection Z J bij.1 inj,
    fun a ha => (fix a ha).1,fun a ha => (fix a ha).2,e,U,c,R,mem,⟨model,read⟩,emb⟩
  obtain ⟨d,db,ad⟩ := iso.function.2.1 D (qn D dq)
  obtain ⟨t,ht,at'⟩ := iso.function.2.1 T (qn T tq)
  have dd := (inv D d).mpr ad
  have tt := (inv T t).mpr at'
  exact ⟨X,B,j,d,t,tr,ax,sub D dq,sub T tq,h,db,ht,dd,tt,
    gh_edges_into_anchored_agree Z hw tr ax h (sub D dq) (sub T tq) db ht dd tt⟩


/- For any specified internally countable batch of real names, one
and the same anchored copy answers all pairs in the batch. It is the
batch which must be small, not D or the root T. -/
include dc in
theorem gh_edges_into_anchored_real_batch {R H : M.Domain} (real : Baire_d J w R)
    (hr : M.MemberSubset H R) (hs : M.CardinalLessOrEqual J H w) (D T : M.Domain) :
    ∃ X A B j d t, GhHullMap Z w X A B j ∧ M.MemberSubset H A ∧
      M.mem d B ∧ M.mem t B ∧ Rd_entry_d d D j ∧ Rd_entry_d t T j ∧
      ∀ p q, M.mem p H → M.mem q H →
        (GhEdgesInto (M:=M) d t p q ↔ GhEdgesInto (M:=M) D T p q) := by
  have hh := gh_thin_count Z real hr hs
  obtain ⟨A,ta,sa,ha,_⟩ := gh_hull_support Z real.1 hh hh
  obtain ⟨X,B,j,d,t,_,_,_,_,h,db,tb,dd,tt,agree⟩ :=
    gh_edges_into_anchored_copy Z real.1 dc ta sa D T
  have incl := ta H ha
  exact ⟨X,A,B,j,d,t,h,incl,db,tb,dd,tt,fun p q ph qh => agree p q (incl p ph) (incl q qh)⟩

/- The literal uncollapse graph itself cannot be substituted for an
HC witness at a real-containing root. This does not rule out other
means of recognizing a correct small copy. -/
include dc in
theorem gh_edge_anchor_map_not_hc {R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (whole : M.MemberSubset R T) (tag : Rd_entry_d t T j) :
    ¬ Kh_counted_d w j := by
  rintro hj
  obtain ⟨v,pair,vj⟩ := tag
  obtain ⟨u,uv,tu⟩ := (kpair_union_l M pair T).mpr (.inr rfl)
  have ht := gh_hc_trans u (gh_hc_trans v (gh_hc_trans j hj v vj) u uv) T tu
  exact gh_real_hull_not_ordinal_small Z real ad dc (real.1.isOrdinal K) whole (gh_thin_small Z real.1 ht)

#print axioms gh_edges_into_anchored_real_batch
#print axioms gh_edge_anchor_map_not_hc

#print axioms gh_edges_into_anchored_agree
#print axioms gh_edges_into_anchored_copy
end UltimateL.Intro.RankMarker
