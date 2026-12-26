import ColumnLCFDVoteOldPrefix
import ColumnLCFDVoteFiberTree
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "N" => hb_model_l Z p
local notation "V" => hb_model_zf_l Z p
local notation "I0" => kp_pair_l (ZF.modelsKP W)
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z E.base po c)
set_option maxHeartbeats 10000000 in
theorem vote_fixed_row_decision {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    (ct:(hb_model_l Z q).mem c E.base.θ)
    {n a U D:(hb_model_l Z p).Domain}
    (nw:(hb_model_l Z p).mem n F.w0) (na:Fn0_d n F.c0 a) (au:Rd_entry_d a U F.F)
    (Dread:∀b,(hb_model_l Z p).mem b D↔Fn0_d n F.k0 b)
    {f A:(hb_model_l Z q).Domain}
    (fr:(hb_model_l Z q).mem f E.base.B) (rank:LCTupleRank C E.base.D c f A)
    (asub:(hb_model_l Z q).MemberSubset ((lcVoteHODMap Z po).map a) A) (fo:Ob_d p' f.val):
    (hb_model_l Z p).mem D U∧
    ∀Y Yc,(hb_model_l Z p).MemberSubset Y D→
      (∀b,(hb_model_l Z p).mem b Yc↔(hb_model_l Z p).mem b D∧¬(hb_model_l Z p).mem b Y)→
      (hb_model_l Z p).mem Y U∨(hb_model_l Z p).mem Yc U:=by
  let j:=lcVoteHODMap Z po
  have nw':(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ (lcVoteHODMap Z po).mem.mpr nw
  have na':Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have read Y (sub:(hb_model_l Z p).MemberSubset Y D):
      ∃V0,LCVoteSet C E.base.D E.base.T.H E.base.T.len (j.map n) E.base.T.κ f (j.map Y) V0∧Ob_d p' V0.val∧
        ((hb_model_l Z p).mem Y U↔StrongStageLarge Z E.base c V0):=by
    have Yo:Ob_d p' (j.map Y).val:=ob_trans_l Z old (oa_bracket_l.mp (ha_oa_l Y.property))
    obtain ⟨V0,vr,vo,eq⟩:=vote_good_read Z E real ord xr deg pair so do' old good space ct fr rank nw' na' asub fo Yo
    refine ⟨V0,vr,vo,((vote_old_row Z E.base F nw na au).trans ?_)⟩
    exact ⟨fun h=>eq.mp h.2,fun h=>⟨fun b by'=>(Dread b).mp (sub b by'),eq.mpr h⟩⟩
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hKP:=ZF.modelsKP hZF
  have complement {Y V0:(hb_model_l Z q).Domain}
      (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len (j.map n) E.base.T.κ f Y V0)
      (vo:Ob_d p' V0.val) (bad:¬StrongStageLarge Z E.base c V0):
      ∃Vc,(∀i,(hb_model_l Z q).mem i Vc↔(hb_model_l Z q).mem i E.base.T.len∧¬(hb_model_l Z q).mem i V0)∧StrongStageLarge Z E.base c Vc:=by
    obtainₛ Vc,cr:=⟪i∈E.base.T.len | i∉V0⟫
    obtain ⟨Pay,pay,det⟩:=source_claim_determinacy Z E.base real ord xr deg pair so do' old good space ct vo
    exact ⟨Vc,cr,(gx_determined_large C (z:=E.base.z) (o:=E.base.o) (fun i iv=>((vr i).mp iv).1) cr pay det).resolve_left bad⟩
  obtain ⟨B,bl,br⟩:=strong_tuple_compare_large Z E ct fr fr rank rank
  have valid i (ib:(hb_model_l Z q).mem i B)
      (s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ i):
      ∃A b b0,LCTupleRank C E.base.D s.c f A∧Fn0_d (j.map n) E.base.T.κ b∧
        (hb_model_l Z q).MemberSubset b A∧(hb_model_l Z p).mem b0 D∧j.map b0=b:=by
    obtain ⟨A,_,rA,_,_⟩:=br i ib s
    obtain ⟨b,bf,bs⟩:=vote_local_prefix Z E s nw' rA
    obtain ⟨b0,eq,bfn⟩:=vote_tuple_old Z E.base F nw bf
    exact ⟨A,b,b0,rA,bf,bs,(Dread b0).mpr bfn,eq⟩
  refine ⟨?_,?_⟩
  · obtain ⟨VD,vd,vdo,iff⟩:=read D (fun _ h=>h)
    apply Classical.byContradiction
    intro bad
    obtain ⟨Vc,cr,lc⟩:=complement vd vdo (fun h=>bad (iff.mpr h))
    obtain ⟨i,ii,ib,_,ic⟩:=source_claim_three Z E.base ct B B Vc bl bl lc
    obtain ⟨s⟩:=E.base.T.stage i ii
    obtain ⟨A,b,b0,rA,bf,bs,bD,eq⟩:=valid i ib s
    exact ((cr i).mp ic).2 ((vote_set_stage_read C E.base.T ii s vd).mpr ⟨A,rA,b,eq ▸ j.mem.mpr bD,bf,bs⟩)
  · intro Y Yc sub comp
    obtain ⟨VY,vy,yo,yi⟩:=read Y sub
    obtain ⟨VZ,vz,zo,zi⟩:=read Yc (fun b bc=>((comp b).mp bc).1)
    apply Classical.byContradiction
    intro bad
    obtain ⟨CY,cy,ly⟩:=complement vy yo (fun h=>bad (.inl (yi.mpr h)))
    obtain ⟨CZ,cz,lz⟩:=complement vz zo (fun h=>bad (.inr (zi.mpr h)))
    obtain ⟨i,ii,ib,icy,icz⟩:=source_claim_three Z E.base ct B CY CZ bl ly lz
    obtain ⟨s⟩:=E.base.T.stage i ii
    obtain ⟨A,b,b0,rA,bf,bs,bD,eq⟩:=valid i ib s
    by_cases by':(hb_model_l Z p).mem b0 Y
    · exact ((cy i).mp icy).2 ((vote_set_stage_read C E.base.T ii s vy).mpr ⟨A,rA,b,eq ▸ j.mem.mpr by',bf,bs⟩)
    · have bz: (hb_model_l Z p).mem b0 Yc:=(comp b0).mpr ⟨bD,by'⟩
      exact ((cz i).mp icz).2 ((vote_set_stage_read C E.base.T ii s vz).mpr ⟨A,rA,b,eq ▸ j.mem.mpr bz,bf,bs⟩)
end
#print axioms vote_fixed_row_decision
end UltimateL.RouteCol.LCFD


