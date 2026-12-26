import UBPointedResponseCylinder
import YesMetaZFC.SetTheory.Descriptive.Topology.Analytic
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1800000

set_predicate VpPointedFrame / vpPointedFrame_m (w R L H σ z r x y) in M using Z.1,J :=
  ⟪r ∈ R ∧ x ∈ R ∧ y ∈ R ∧ Gm_follows_d[false] (w,σ,r) ∧
    re_sat_l(L,r,x) ∧ re_sat_l(H,r,y) ∧ re_sat_l(L,x,z)⟫
set_predicate VpPointedNode / vpPointedNode_m (w R L H σ z N a) in M using Z,Z.1,J :=
  ⟪∃ r x y t,VpPointedFrame(w,R,L,H,σ,z,r,x,y) ∧ Rp_d(N,y,x,t) ∧ a ⊆ t⟫

theorem vp_pointed_frame_tree {w R L H σ z N F : M.Domain}
    (fs : Fseq_space_d J w w F) :
    ∃ U,Tree_d F U ∧ ∀ a,M.mem a U ↔ M.mem a F ∧ VpPointedNode Z w R L H σ z N a := by
  -- Keep the existing public parameter for compatibility.
  have _ := fs
  obtainₛ U,law := ⟪a ∈ F | VpPointedNode(w,R,L,H,σ,z,N,a)⟫
  refine ⟨U,⟨fun a ha=>((law a).mp ha).1,fun a ha b bf sub=>?_⟩,law⟩
  obtain ⟨_,r,x,y,t,frame,rp,at'⟩ := (law a).mp ha
  exact (law b).mpr ⟨bf,r,x,y,t,frame,rp,fun u ub=>at' u (sub u ub)⟩

/-- Any finite paired prefix shared by two plays determines both
their input and output values on that prefix, and all game moves
before its length. -/
theorem vp_paired_prefix_matches {w R L H N b k t t' r r' x x' y y' : M.Domain}
    (real : Baire_d J w R) (clock : Turns Z w L H) (np : Npair_d J w N)
    (kw : M.mem k w) (bf : M.IsSetFunctionFromTo J b k w)
    (rr : M.mem r R) (rr' : M.mem r' R)
    (xr : M.mem x R) (xr' : M.mem x' R) (yr : M.mem y R) (yr' : M.mem y' R)
    (rx : Re_d J L r x) (ry : Re_d J H r y) (rx' : Re_d J L r' x') (ry' : Re_d J H r' y')
    (qt : Rp_d J N y x t) (qt' : Rp_d J N y' x' t')
    (bt : M.MemberSubset b t) (bt' : M.MemberSubset b t') :
    (∀ i,M.mem i k → ∀ a,Rd_entry_d i a x ↔ Rd_entry_d i a x') ∧
    (∀ i,M.mem i k → ∀ a,Rd_entry_d i a y ↔ Rd_entry_d i a y') ∧
    (∀ i,M.mem i k → ∀ a,Rd_entry_d i a r ↔ Rd_entry_d i a r') := by
  -- Keep the existing public parameter for compatibility.
  have _ := rr
  have _ := rr'
  obtain ⟨u,v,uf,vf,uv⟩ := rp_decode_l J Z np bf
  obtain ⟨uy,vx⟩ := (rp_subset_l J np uf vf uv qt).mp bt
  obtain ⟨uy',vx'⟩ := (rp_subset_l J np uf vf uv qt').mp bt'
  have at_eq {f g h : M.Domain} (hf : M.IsSetFunctionFromTo J f k w)
      (hg : M.IsSetFunction J g) (hh : M.IsSetFunction J h)
      (fg : M.MemberSubset f g) (fh : M.MemberSubset f h) :
      ∀ i,M.mem i k → ∀ a,Rd_entry_d i a g ↔ Rd_entry_d i a h := by
    intro i ik a
    obtain ⟨p,_,ip⟩ := hf.2.2 i ik
    have move {t : M.Domain} (sub : M.MemberSubset f t) : Rd_entry_d i p t := by
      obtain ⟨c,cp,cf⟩ := ip
      exact ⟨c,cp,sub c cf⟩
    exact ⟨fun ia=>hg.2 i p a (move fg) ia ▸ move fh,fun ia=>hh.2 i p a (move fh) ia ▸ move fg⟩
  have xx := at_eq vf ((real.2 x).mp xr).1 ((real.2 x').mp xr').1 vx vx'
  have yy := at_eq uf ((real.2 y).mp yr).1 ((real.2 y').mp yr').1 uy uy'
  refine ⟨xx,yy,fun i ik a=>?_⟩
  have iw := (real.1.isOrdinal K).transitive k kw i ik
  obtain ⟨j,jw,ji⟩ := clock.cover i iw
  rcases ji with lj|hj
  · have jk := (clock.lowL j i lj).elim (fun h=>h.symm ▸ ik) (fun ji=>(real.1.members_areOrdinals K k kw).transitive i ik j ji)
    have first {r x : M.Domain} (h : Re_d J L r x) :
        Rd_entry_d j a x ↔ Rd_entry_d i a r := (h.2 j a).trans
      ⟨fun ⟨m,jm,ma⟩=>clock.left.1.1.2 j i m lj jm ▸ ma,fun ia=>⟨i,lj,ia⟩⟩
    exact (first rx).symm.trans ((xx j jk a).trans (first rx'))
  · have jk := (real.1.members_areOrdinals K k kw).transitive i ik j (clock.lowH j i hj)
    have second {r y : M.Domain} (h : Re_d J H r y) :
        Rd_entry_d j a y ↔ Rd_entry_d i a r := (h.2 j a).trans
      ⟨fun ⟨m,jm,ma⟩=>clock.right.1.1.2 j i m hj jm ▸ ma,fun ia=>⟨i,hj,ia⟩⟩
    exact (second ry).symm.trans ((yy j jk a).trans (second ry'))

/-- A true branch through the paired frame tree realizes a valid
full play, not just a list of finite satisfiable tests. -/
theorem vp_pointed_frame_branch {w R L H σ z N F U t : M.Domain}
    (real : Baire_d J w R) (clock : Turns Z w L H) (np : Npair_d J w N)
    (fs : Fseq_space_d J w w F)
    (read : ∀ a,M.mem a U → M.mem a F ∧ VpPointedNode Z w R L H σ z N a)
    (tr : M.mem t R) (branch : Branch_d F U t) (zr : M.mem z R) :
    ∃ r x y,VpPointedFrame Z w R L H σ z r x y ∧ Rp_d J N y x t := by
  have tf := (real.2 t).mp tr
  obtain ⟨y,x,yf,xf,yt⟩ := rp_decode_l J Z np tf
  have yr := (real.2 y).mpr yf
  have xr := (real.2 x).mpr xf
  obtain ⟨r,rf,rx,ry⟩ := clock.join xf yf
  have rr := (real.2 r).mpr rf
  have check k (kw : M.mem k w) :
      ∃ r' x' y',VpPointedFrame Z w R L H σ z r' x' y' ∧
        (∀ i,M.mem i k → ∀ a,Rd_entry_d i a x ↔ Rd_entry_d i a x') ∧
        (∀ i,M.mem i k → ∀ a,Rd_entry_d i a y ↔ Rd_entry_d i a y') ∧
        (∀ i,M.mem i k → ∀ a,Rd_entry_d i a r ↔ Rd_entry_d i a r') := by
    obtain ⟨b,bf,bt,_⟩ := ds_prefix_l J Z real.1 tf kw
    have bs := (ds_restrict_iff_l J bf tf.1).mp bt
    obtain ⟨_,r',x',y',t',frame,qt',bt'⟩ := read b (branch b ((fs b).mpr ⟨k,kw,bf⟩) bs)
    obtain ⟨rr',xr',yr',win',rx',ry',fixed'⟩ := frame
    exact ⟨r',x',y',⟨rr',xr',yr',win',rx',ry',fixed'⟩,
      vp_paired_prefix_matches Z real clock np kw bf rr rr' xr xr' yr yr' rx ry rx' ry' yt qt' bs bt'⟩
  have follow : Gm_follows_d J false w σ r := by
    intro n nw turn s cut a na
    obtain ⟨k,sk,kw⟩ := real.1.1.2 n nw
    obtain ⟨r',x',y',frame,_,_,mt⟩ := check k kw
    have na' := (mt n sk.predecessor_mem a).mp na
    have sf : M.IsSetFunctionFromTo J s n w := cut.isSetFunctionFromTo rf ((real.1.isOrdinal K).transitive n nw)
    have r'f := (real.2 r').mp frame.1
    obtain ⟨s',sf',cut',_⟩ := ds_prefix_l J Z real.1 r'f nw
    have eq : s=s' := by
      apply sf.1.1.eq_of_pairMember_iff Z.1 sf'.1.1
      intro i v
      exact (cut.2 i v).trans ((and_congr_right fun in'=>mt i ((sk i).mpr (.inl in')) v).trans (cut'.2 i v).symm)
    exact eq.symm ▸ frame.2.2.2.1 n nw turn s' cut' a na'
  have fixed : Re_d J L x z := by
    refine restrict_by (Z:=Z) clock.left.1 xf ((real.2 z).mp zr) ?_
    intro i j a ij ia
    obtain ⟨k,sk,kw⟩ := real.1.1.2 j (clock.left.1.output_mem_of_pairMember ij)
    obtain ⟨r',x',y',frame,mt,_,_⟩ := check k kw
    obtain ⟨m,im,ma⟩ := (frame.2.2.2.2.2.2.2 i a).mp ia
    obtain rfl := clock.left.1.1.2 i j m ij im
    exact (mt j sk.predecessor_mem a).mpr ma
  exact ⟨r,x,y,⟨rr,xr,yr,follow,rx,ry,fixed⟩,yt⟩

#print axioms vp_pointed_frame_tree
#print axioms vp_paired_prefix_matches
#print axioms vp_pointed_frame_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
