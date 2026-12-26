import UltimateL_WoodinGHPrincipalRows

/-! A tree with a single fixed witness function has an actual principal
homogeneous system, at every required bound. This is a closed-column
case of the negative-system interface, not Martin--Solovay for an
arbitrary low-definition column. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z in
private theorem gh_principal_row_at {w p b A F s n U : M.Domain}
    (read : ∀ s U, Rd_entry_d s U F ↔ M.mem s A ∧ GhPrincipalRow w p b s U)
    (fs : Fn0_d n w s) (su : Rd_entry_d s U F) :
    ∃ X r, Rq_words_d n p X ∧ Fn0_d n p r ∧ M.MemberSubset r b ∧ GhPrincipal X r U := by
  obtain ⟨_,m,_,X,r,fs',hd,rf,rb,hU⟩ := (read s U).mp su
  obtain rfl : n = m := Structure.IsDomainOf.eq Z.1
    (fn0_function_l K fs).2.1 (fn0_function_l K fs').2.1
  exact ⟨X,r,hd,rf,rb,hU⟩

include Z in
private theorem gh_principal_prefix_member {w p b n m r s : M.Domain}
    (bf : Fn0_d w p b) (nm : M.MemberSubset n m)
    (fr : Fn0_d n p r) (fs : Fn0_d m p s)
    (rb : M.MemberSubset r b) (sb : M.MemberSubset s b) :
    M.MemberSubset r s := by
  have cr := (ds_restrict_iff_l J (fn0_function_l K fr) (fn0_function_l K bf).1).mpr rb
  have cs := (ds_restrict_iff_l J (fn0_function_l K fs) (fn0_function_l K bf).1).mpr sb
  intro k kr
  obtain ⟨i,ip,a,ap,ia⟩ := fr.1 k kr
  obtain ⟨l,il,ls⟩ := (cs.2 i a).mpr ⟨nm i ip,((cr.2 i a).mp ⟨k,ia,kr⟩).2⟩
  exact kpair_unique_l M Z.1 il ia ▸ ls

set_option maxHeartbeats 750000 in
include Z in
theorem gh_principal_strong_homogeneity {w p b A C F Q G T : M.Domain}
    (hw : M.IsOmega w) (bf : Fn0_d w p b)
    (indices : Fseq_space_d J w w A) (tab : Fn0_d A C F)
    (read : ∀ s U, Rd_entry_d s U F ↔ M.mem s A ∧ GhPrincipalRow w p b s U)
    (space : Fseq_space_d J w Q G)
    (fixed : ∀ x, Fn0_d w w x → Tp_projection_d J w w Q G T x →
      ∃ q, Fn0_d w Q q ∧ Branch_d G T q ∧ Td_zip_d x b q) :
    StrongPrefixHomogeneity Z w p Q G T F := by
  intro x xf xp N nRead
  have get (n U) (nU : Rd_entry_d n U N) :
      ∃ X r, Rq_words_d n p X ∧ Fn0_d n p r ∧ M.MemberSubset r b ∧ GhPrincipal X r U := by
    obtain ⟨_,s,sf,_,su⟩ := (nRead n U).mp nU
    exact gh_principal_row_at Z read sf su
  refine ⟨?_,?_,?_⟩
  · intro n m U V nu mv nm
    obtain ⟨X,r,xx,fr,rb,up⟩ := get n U nu
    obtain ⟨Y,s,yy,fs,sb,vp⟩ := get m V mv
    refine ⟨X,Y,xx,yy,?_⟩
    intro D dx
    obtainₛ E,law := ⟪y ∈ Y | ∃ a ∈ D, a ⊆ y⟫
    refine ⟨E,law,⟨?_,?_⟩⟩
    · intro dU
      have rd := ((up D).mp dU).2
      exact (vp E).mpr ⟨fun y h => ((law y).mp h).1,
        (law s).mpr ⟨(yy s).mpr fs,r,rd,gh_principal_prefix_member Z bf nm fr fs rb sb⟩⟩
    · intro eV
      obtain ⟨_,a,aD,as'⟩ := (law s).mp ((vp E).mp eV).2
      have af := (xx a).mp (dx a aD)
      have ab : M.MemberSubset a b := fun v hv => sb v (as' v hv)
      have ra := ((ds_restrict_iff_l J (fn0_function_l K fr) (fn0_function_l K bf).1).mpr rb).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K af) (fn0_function_l K bf).1).mpr ab)
      exact (up D).mpr ⟨dx,ra.symm ▸ aD⟩
  · intro n nw
    obtain ⟨q,qf,qb,qxb⟩ := fixed x xf xp
    obtain ⟨s,sf,sCut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sCut
    obtain ⟨U,_,sU⟩ := tab.2.1 s ((indices s).mpr ⟨n,nw,sf⟩)
    have nU := (nRead n U).mpr ⟨nw,s,fn0_of_function_l K sf,sx,sU⟩
    obtain ⟨X,r,xx,rf,rb,up⟩ := get n U nU
    have rCut := (ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr rb
    obtain ⟨t,tf,tCut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K qf) nw
    have tT := qb t ((space t).mpr ⟨n,nw,tf⟩)
      ((ds_restrict_iff_l J tf (fn0_function_l K qf).1).mp tCut)
    have zip := Td_zip_d.restrict_l Z qxb sCut rCut tCut
    obtainₛ E,sec := ⟪v ∈ X | ∃ a ∈ T, Fn0_d(n,Q,a) ∧ Td_zip_d(s,v,a)⟫
    have er := (sec r).mpr ⟨(xx r).mpr rf,t,tT,fn0_of_function_l K tf,zip⟩
    exact ⟨E,U,X,s,nU,(up E).mpr ⟨fun v h => ((sec v).mp h).1,er⟩,
      xx,fn0_of_function_l K sf,sx,sec⟩
  · intro _ _ _ hits
    refine ⟨b,bf,?_⟩
    intro n E ne
    obtain ⟨U,nU,eU⟩ := hits n E ne
    obtain ⟨X,r,_,rf,rb,up⟩ := get n U nU
    exact ⟨r,((up E).mp eU).2,rf,rb⟩

private theorem gh_hod_above_two (w τ μ : H.Domain) (hw : H.IsOrdinal w)
    (ht : H.IsOrdinal τ) (hm : H.IsOrdinal μ) :
    ∃ k : H.Domain, H.IsOrdinal k ∧ H.mem w k ∧ H.mem τ k ∧ H.mem μ k := by
  let K₀ := ZF.modelsKP W
  have next {a c : H.Domain} (oa : H.IsOrdinal a) (oc : H.IsOrdinal c) :
      ∃ b : H.Domain, H.IsOrdinal b ∧ H.mem a b ∧ H.mem c b := by
    rcases KP.ordinal_trichotomy_l K₀ oa oc with rfl | ac | ca
    · obtain ⟨b,ord,sc⟩ := KP.ordinal_successor_l K₀ oc
      exact ⟨b,ord,(sc a).mpr (.inr fun _ => Iff.rfl),(sc a).mpr (.inr fun _ => Iff.rfl)⟩
    · obtain ⟨b,ord,sc⟩ := KP.ordinal_successor_l K₀ oc
      exact ⟨b,ord,(sc a).mpr (.inl ac),(sc c).mpr (.inr fun _ => Iff.rfl)⟩
    · obtain ⟨b,ord,sc⟩ := KP.ordinal_successor_l K₀ oa
      exact ⟨b,ord,(sc a).mpr (.inr fun _ => Iff.rfl),(sc c).mpr (.inl ca)⟩
  obtain ⟨l,ol,wl,tl⟩ := next hw ht
  obtain ⟨k,ok,lk,mk⟩ := next ol hm
  exact ⟨k,ok,ok.transitive l lk w wl,ok.transitive l lk τ tl,mk⟩

set_option maxHeartbeats 750000 in
/-- An exact projected negative tree with a fixed OD witness function
yields all the strong-measure columns at once. No measured table or
measure completeness is an input. -/
theorem gh_negative_systems_of_fixed_witness (d : RankCut W) {w : H.Domain}
    (hw : H.IsOmega w) {p b Q G T : M.Domain} (op : M.IsOrdinal p)
    (bf : Fn0_d w.val p b) (ob : Od_d b)
    (prod : M.IsCartesianProduct J Q w.val p) (space : Fseq_space_d J w.val Q G)
    (tree : Tree_d G T) (ot : Od_d T) {query : M.Domain → Prop}
    (exactQuery : ∀ x, Fn0_d w.val w.val x →
      (Tp_projection_d J w.val w.val Q G T x ↔ ¬ query x))
    (fixed : ∀ x, Fn0_d w.val w.val x → Tp_projection_d J w.val w.val Q G T x →
      ∃ q, Fn0_d w.val Q q ∧ Branch_d G T q ∧ Td_zip_d x b q) :
    GhNegativeSystems Z d w query := by
  let e := ghHodIncl Z
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  obtain ⟨A,aspace⟩ := ZF.fseq_space_exists_l I W hw w
  have inds := image_fseq_l W Z e.map e.inj e.full hw hw' aspace
  obtain ⟨D,F,tab,graph,read⟩ := gh_principal_actual_table Z hw' bf inds
  have of := gh_principal_table_od Z hw' (od_ordinal_l Z op) ob (hod_od_l A.property) graph
  have hom := gh_principal_strong_homogeneity Z hw' bf inds tab read space fixed
  intro τ μ ht hm _ _
  obtain ⟨k,ok,wk,tk,mk⟩ := gh_hod_above_two Z w τ μ (hw.isOrdinal (ZF.modelsKP W)) ht hm
  refine ⟨k,ok,wk,tk,mk,p,A.val,Q,G,T,D,F,op,inds,prod,space,tree,ot,of,tab,?_,hom,exactQuery⟩
  intro s n U _ fs su
  obtain ⟨X,r,xx,rf,_,up⟩ := gh_principal_row_at Z read fs su
  have cert := gh_principal_complete Z ((xx r).mpr rf) up
  exact ⟨X,xx,cert.1,cert.2 k.val⟩

#print axioms gh_principal_strong_homogeneity
#print axioms gh_negative_systems_of_fixed_witness
end UltimateL.Intro.RankMarker
