import UltimateL_WoodinGHNamedSections
import UltimateL_WoodinHCGuardTrack
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags

/-! A ranked validity tree checks actual HC decodes directly. This
works in ZF: the branch already supplies the rank which is needed for
Mostowski collapse, so no choice of a descending sequence is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem gh_rank_name_iff {w z Ω f g b : M.Domain}
    (hw : M.IsOmega w) (oh : M.IsHartogsNumber J Ω w)
    (idx : Kc_index_d J w f g) (bf : Fn0_d w w b) :
    (∃ x, Kh_counted_d w x ∧ Kh_name_d w z f g b x) ↔
    ∃ D L r, M.MemberSubset D w ∧ Kc_rel_d f g b D L ∧ M.mem z D ∧
      Wc_ext_d D L ∧ M.IsSetFunctionFromTo J r D Ω ∧
      ∀ i j a c, Rd_entry_d i j L → Rd_entry_d i a r → Rd_entry_d j c r → M.mem a c := by
  constructor
  · rintro ⟨x,_,D,Y,F,name⟩
    obtain ⟨D',L,_,sub,read⟩ := kc_relation_decode_l Z hw idx bf
    have eq : D' = D := Z.1.eq_of_same_members _ _ fun i =>
      ⟨fun h => (name.2.1 i (sub i h)).mpr ((read.carrier i).mp h),
       fun h => (read.carrier i).mpr ((name.2.1 i (name.1 i h)).mp h)⟩
    subst D'
    obtain ⟨S,wf,mems⟩ := wf_membership_l Z Y
    have edges {i j a c} (ia : Rd_entry_d i a F) (jc : Rd_entry_d j c F) :
        Rd_entry_d i j L ↔ M.mem a c := (read.edges i j).trans (name.edge_l ia jc)
    have ranked := wf_of_map_l Z wf name.fn_l (fun i j a c ij ia jc =>
      (mems a c).mpr ⟨(name.fn_l.bound_l ia).2,(name.fn_l.bound_l jc).2,(edges ia jc).mp ij⟩)
    have ext : Wc_ext_d D L := by
      intro i iD j jD h
      obtain ⟨a,aY,ia⟩ := name.fn_l.2.1 i iD
      obtain ⟨c,_,jc⟩ := name.fn_l.2.1 j jD
      have ac : a = c := Z.1.eq_of_same_members _ _ fun t => ⟨fun ta => by
        obtain ⟨k,_,kt,ki⟩ := name.child_l ia ta
        exact (edges kt jc).mp ((h k (name.fn_l.bound_l kt).1).mp ((read.edges k i).mpr ki)),
        fun tc => by
          obtain ⟨k,_,kt,kj⟩ := name.child_l jc tc
          exact (edges kt ia).mp ((h k (name.fn_l.bound_l kt).1).mpr ((read.edges k j).mpr kj))⟩
      exact name.2.2.2.2.2.2.1 i iD j jD a aY ia (ac.symm ▸ jc)
    obtain ⟨r,rf,less⟩ := (wf_on_naturals_iff_bounded_ranking Z hw oh sub).mp ranked
    exact ⟨D,L,r,sub,read,name.2.2.1,ext,rf,less⟩
  · rintro ⟨D,L,r,sub,read,root,ext,rf,less⟩
    have wf := (wf_on_naturals_iff_bounded_ranking Z hw oh sub).mpr ⟨r,rf,less⟩
    obtain ⟨Y,F,tr,_,bij,edge⟩ := wc_iso_l K (ZF.separates_l Z) wf ext
    obtain ⟨x,_,rootx⟩ := bij.1.1.2.2 z root
    have iso : Kc_iso_d w z f g b D Y F x :=
      ⟨sub,fun i _ => read.carrier i,root,tr,fn0_of_function_l K bij.1.1,bij.2,
        fun i _ j _ a _ => bij.1.2 i j a,rootx,
        fun i _ j _ a _ c _ ia jc => (read.edges i j).symm.trans (edge i j a c ia jc)⟩
    exact ⟨x,⟨Y,iso.cover_kp_l K⟩,D,Y,F,iso⟩

include Z in
private theorem gh_ranked_zip {n X Y P a b : M.Domain}
    (prod : M.IsCartesianProduct J P X Y) (fa : Fn0_d n X a) (fb : Fn0_d n Y b) :
    ∃ q, Fn0_d n P q ∧ M.IsLeftFunctionProjection J a q n X ∧
      M.IsRightFunctionProjection J b q n Y := by
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z prod fa fb
  refine ⟨q,qf,⟨fn0_function_l K fa,?_⟩,⟨fn0_function_l K fb,?_⟩⟩
  · intro k x
    constructor
    · intro kx
      obtain ⟨y,_,ky⟩ := fb.2.1 k (fa.bound_l kx).1
      obtain ⟨p,pair⟩ := (J).total x y
      exact ⟨p,y,(zip k p).mpr ⟨x,y,kx,ky,pair⟩,pair⟩
    · rintro ⟨p,y,kp,pair⟩
      obtain ⟨u,v,ku,_,read⟩ := (zip k p).mp kp
      exact (kpair_injective_l M read pair).1 ▸ ku
  · intro k y
    constructor
    · intro ky
      obtain ⟨x,_,kx⟩ := fa.2.1 k (fb.bound_l ky).1
      obtain ⟨p,pair⟩ := (J).total x y
      exact ⟨p,x,(zip k p).mpr ⟨x,y,kx,ky,pair⟩,pair⟩
    · rintro ⟨p,x,kp,pair⟩
      obtain ⟨u,v,_,kv,read⟩ := (zip k p).mp kp
      exact (kpair_injective_l M read pair).2 ▸ kv

set_option maxHeartbeats 650000 in
include Z in
theorem gh_ranked_name_projected_tree {w z Ω f g U Q G : M.Domain}
    (hw : M.IsOmega w) (oh : M.IsHartogsNumber J Ω w)
    (zw : M.mem z w) (idx : Kc_index_d J w f g)
    (prod : M.IsCartesianProduct J U Ω w) (outer : M.IsCartesianProduct J Q w U)
    (words : Fseq_space_d J w Q G) :
    ∃ T, Tree_d G T ∧ HCGuardUniqueTree Z T w Ω U Q G z f g ∧
      ∀ b, Tp_projection_d J w w Q G T b ↔
        Fn0_d w w b ∧ ∃ x, Kh_counted_d w x ∧ Kh_name_d w z f g b x := by
  classical
  obtain ⟨T,tree,nodes⟩ := hc_guard_synchronized_tree Z (z := z) (f := f) (g := g) prod outer words
  obtainₛ e, ie := ⟪idₛ(w)⟫ using J
  have wΩ := (oh.2 w (hw.isOrdinal K)).mpr ⟨e,ie.1⟩
  have zΩ := oh.1.transitive w wΩ z zw
  refine ⟨T,tree,nodes,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨q,qf,qb,left⟩
    have bf := fn0_of_function_l K left.1
    obtain ⟨p,t,h,s,tracks⟩ := hc_guard_tracks_exists Z prod outer qf
    have eq : p = b := (tracks.1.1.1.1).eq_of_pairMember_iff Z.1 left.1.1.1
      (fun i a => (tracks.1.2 i a).trans (left.2 i a).symm)
    subst p
    have hs := fn0_of_function_l K tracks.2.2.2.1
    obtain ⟨D,L,_,sub,read⟩ := kc_relation_decode_l Z hw idx bf
    have ok := hc_guard_synchronized_branch Z hw words qf tracks nodes qb
    obtain ⟨root,less,sep⟩ := (hc_guard_full_tracks_iff Z hw zw idx bf read sub hs).mp ok
    have ext := (kc_extensionality_witness_track Z hw idx sub).mpr ⟨s,hs,sep⟩
    obtainₛ r,cut := ⟪h ↾ D⟫ using J
    have rf := cut.isSetFunctionFromTo tracks.2.2.1.1 sub
    refine ⟨bf,(gh_rank_name_iff Z hw oh idx bf).mpr ⟨D,L,r,sub,read,root,ext,rf,?_⟩⟩
    intro i j a c ij ia jc
    exact less i j a c ij ((cut.2 i a).mp ia).2 ((cut.2 j c).mp jc).2
  · rintro ⟨bf,name⟩
    obtain ⟨D,L,r,sub,read,root,ext,rf,less⟩ := (gh_rank_name_iff Z hw oh idx bf).mp name
    obtain ⟨s,sf,sep⟩ := (kc_extensionality_witness_track Z hw idx sub).mp ext
    obtainₛ (point) h,hf,hh := ⟪i ∈ w ↦ a ∈ Ω |
      (i ∈ D ∧ rd_entry0_sat_l(i,a,r)) ∨ (i ∉ D ∧ a = z)⟫ using J
    case value =>
      intro i iw
      by_cases id : M.mem i D
      · obtain ⟨a,ha,ia⟩ := rf.2.2 i id
        exact ⟨a,ha,Or.inl ⟨id,ia⟩,fun c q =>
          q.elim (fun q => rf.1.2 i a c ia q.2) (fun q => (q.1 id).elim)⟩
      · exact ⟨z,zΩ,Or.inr ⟨id,rfl⟩,fun c q =>
          q.elim (fun q => (id q.1).elim) (fun q => q.2.symm)⟩
    have rk i j a c (ij : Rd_entry_d i j L) (ia : Rd_entry_d i a h) (jc : Rd_entry_d j c h) : M.mem a c := by
      have v := (read.edges i j).mp ij
      have id := (read.carrier i).mpr v.1
      have jd := (read.carrier j).mpr v.2.1
      exact less i j a c ij (((hh i a).mp ia).2.elim (fun q => q.2) (fun q => (q.1 id).elim))
        (((hh j c).mp jc).2.elim (fun q => q.2) (fun q => (q.1 jd).elim))
    have pass := (hc_guard_full_tracks_iff Z (h := h) hw zw idx bf read sub sf).mpr ⟨root,rk,sep⟩
    obtain ⟨t,tf,hl,sr⟩ := gh_ranked_zip Z prod (fn0_of_function_l K hf) sf
    obtain ⟨q,qf,bl,tr⟩ := gh_ranked_zip Z outer bf tf
    have full : HCGuardTracks Z w w Ω U q b t h s := ⟨bl,tr,hl,sr⟩
    refine ⟨q,fn0_function_l K qf,fun n nf sub' => ?_,bl⟩
    obtain ⟨l,lw,fl⟩ := (words n).mp nf
    obtain ⟨p,t',h',s',tracks⟩ := hc_guard_tracks_exists Z prod outer fl
    obtain ⟨pp,_,ph,ps⟩ := hc_guard_tracks_prefix Z sub' tracks full
    exact (nodes n).mpr ⟨nf,l,lw,fl,p,t',h',s',tracks,hc_guard_mono_three ph ps pp pass⟩

set_option maxHeartbeats 650000 in
/-- An actual OD tree for the checked HC names, in the given HOD
indexing, in ZF alone. The rank and extensionality certificates are
read directly, and the ordinal-alphabet chart is constructed in HOD. -/
theorem gh_ranked_od_name_tree {w z f g : (hod_model_l Z).Domain} {R : M.Domain}
    (real : Baire_d J w.val R) (zw : (hod_model_l Z).mem z w)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z)))) w f g) :
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔
        M.mem b R ∧ ∃ x, Kh_counted_d w.val x ∧ Kh_name_d w.val z.val f.val g.val b x := by
  let H := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let I := kp_pair_l (ZF.modelsKP W)
  let e := ghHodIncl Z
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have up := image_omega_kp_l e.map e.inj e.full W K hv
  have vw : v = w := Subtype.ext (up.eq_l Z.1 real.1)
  have hw : H.IsOmega w := vw ▸ hv
  have idx' := idx.image_l W Z e.map e.inj e.full hw
  obtain ⟨Ω,oh⟩ := ZF.exists_hartogsNumber Z J w.val
  let A : H.Domain := ⟨Ω,hod_ordinal_l Z oh.1⟩
  have ordA : H.IsOrdinal A := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oh.1
  obtain ⟨U,u⟩ := ZF.exists_cartesianProduct W I A w
  obtain ⟨κ,c,ord,bij⟩ := hc_ordinal_product_chart W ordA (hw.isOrdinal (ZF.modelsKP W)) u
  obtain ⟨Q,q⟩ := ZF.exists_cartesianProduct W I w U
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct W I w κ
  obtain ⟨F,fF⟩ := ZF.fseq_space_exists_l I W hw Q
  obtain ⟨G,fG⟩ := ZF.fseq_space_exists_l I W hw P
  have outProd := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full u
  have outQ := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full q
  have outP := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full p
  have outF := image_fseq_l W Z e.map e.inj e.full hw real.1 fF
  have outG := image_fseq_l W Z e.map e.inj e.full hw real.1 fG
  obtain ⟨T,tree,nodes,coverage⟩ := gh_ranked_name_projected_tree Z real.1 oh zw idx' outProd outQ outF
  have ot := od_hc_guard_tree Z nodes (hod_od_l w.property) (hod_od_l A.property)
    (hod_od_l U.property) (hod_od_l Q.property) (hod_od_l F.property)
    (hod_od_l z.property) (hod_od_l f.property) (hod_od_l g.property)
  obtain ⟨S,st,os,proj⟩ := od_hc_ordinal_relabel Z real.1 outQ outP outF outG tree
    (KP.kp_bijection_image_l (ZF.modelsKP W) K e.map e.inj e.full bij)
    (hod_od_l c.property) (hod_od_l P.property) (hod_od_l G.property) ot
  refine ⟨κ.val,P.val,G.val,S,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp ord,
    outP,outG,st,os,fun b => (proj b).trans ((coverage b).trans ?_)⟩
  exact and_congr_left' ((real.2 b).trans ⟨fn0_of_function_l K,fn0_function_l K⟩).symm

#print axioms gh_ranked_name_projected_tree
#print axioms gh_ranked_od_name_tree
end UltimateL.Intro.RankMarker
