import ColumnLCFDNormalAppend
import ColumnLCFDActualVoteFamily
import ColumnLCFDSourceFiniteTuple
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 25000000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP V)
local notation "I1" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- Actual normality of the canonical old HOD vote family, 5.34. -/
theorem actual_vote_normal {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 4 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (F:ActualVoteFamily Z E.base po c)
    (wk:(hb_model_l Z p).mem F.w0 F.k0) (kc:(hb_model_l Z p).mem F.k0 F.c0):
    En_normal_d F.w0 F.k0 F.c0 F.F:=by
  let j:=lcVoteHODMap Z po
  intro n a U D f i α A nw na au sp ff ia auA reg
  have imagefn {n κ f:(hb_model_l Z p).Domain}:Fn0_d n κ f↔Fn0_d (j.map n) (j.map κ) (j.map f):=
    image_fn0_weak_iff_l (ZF.modelsKP V) W.1 j.map j.inj j.full
  have ent a b G:Rd_entry_d a b G↔Rd_entry_d (j.map a) (j.map b) (j.map G):=
    image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..
  have nwL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have naL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ imagefn.mp na
  have iaL:Rd_entry_d (j.map i) (j.map α) (j.map a):=(ent ..).mp ia
  have kL:(hb_model_l Z q).mem E.base.T.κ c:=by
    have h: (hb_model_l Z q).mem ((lcVoteHODMap Z po).map F.k0) ((lcVoteHODMap Z po).map F.c0):=j.mem.mpr kc
    rw [F.kEq,F.cEq] at h
    exact h
  have wL:(hb_model_l Z q).mem E.base.v E.base.T.κ:=by
    have h:(hb_model_l Z q).mem ((lcVoteHODMap Z po).map F.w0) ((lcVoteHODMap Z po).map F.k0):=j.mem.mpr wk
    rw [F.wEq,F.kEq] at h
    exact h
  have zk:(hb_model_l Z q).mem E.base.z E.base.T.κ:=(E.base.T.oθ.mem E.base.T.kθ).transitive E.base.v wL E.base.z E.base.zw
  have zc:(hb_model_l Z q).mem E.base.z c:=(E.base.hart.1.mem ct).transitive E.base.T.κ kL E.base.z zk
  have ffL:(hb_model_l Z q).IsSetFunctionFromTo I1 (j.map f) (j.map D) E.base.T.κ:=
    fn0_function_l (ZF.modelsKP W) (F.kEq ▸ imagefn.mp ff)
  have DspaceL:∀b,(hb_model_l Z q).mem b (j.map D)↔Fn0_d (j.map n) E.base.T.κ b:=by
    intro b
    constructor
    · intro bd
      obtain ⟨b0,bd0,rfl⟩:=(j.full D b).mp bd
      exact F.kEq ▸ imagefn.mp ((sp b0).mp bd0)
    · intro bf
      have ωL:(hb_model_l Z q).IsOmega (j.map F.w0):=F.wEq.symm ▸ E.base.real.1
      have all:=image_fseq_l V W j.map j.inj j.full F.wo ωL F.smallSpec
      obtain ⟨b0,bm,rfl⟩:=(j.full F.small b).mp ((all b).mpr ⟨j.map n,j.mem.mpr nw,
        fn0_function_l (ZF.modelsKP W) (F.kEq.symm ▸ bf)⟩)
      exact j.mem.mpr ((sp b0).mpr (imagefn.mpr (F.kEq.symm ▸ bf)))
  have auL:Rd_entry_d (j.map a) (j.map U) (j.map F.F):=(ent ..).mp au
  have row:=vote_family_row_read C F.fam auL naL
  obtain ⟨Ap,At,vote⟩:=(row (j.map A)).mp (j.mem.mpr auA)
  have regL s (sa:(hb_model_l Z q).mem s (j.map A)) x y (fx:Rd_entry_d s x (j.map f)) (iy:Rd_entry_d (j.map i) y s):
      (hb_model_l Z q).mem x y:=by
    have xκ:=ffL.output_mem_of_pairMember fx
    have yκ:=((At s sa).bound_l iy).2
    obtain ⟨s0,sa0,rfl⟩:=(j.full A s).mp sa
    obtain ⟨x0,xk0,rfl⟩:=(j.full F.k0 x).mp (F.kEq.symm ▸ xκ)
    obtain ⟨y0,yk0,rfl⟩:=(j.full F.k0 y).mp (F.kEq.symm ▸ yκ)
    exact j.mem.mpr (reg s0 sa0 x0 y0 ((ent ..).mpr fx) ((ent ..).mpr iy))
  have ao:Ob_d p (j.map a).val:=oa_bracket_l.mp (ha_oa_l a.property)
  have fo:Ob_d p (j.map f).val:=oa_bracket_l.mp (ha_oa_l f.property)
  have Ao:Ob_d p (j.map A).val:=oa_bracket_l.mp (ha_oa_l A.property)
  obtain ⟨FA,code,p',cr,rank,asub,pp,good3⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct zc nwL naL ao 3 good
  have prev:Ob_d p' p:=(ordered_pair_ob Z pp).1
  have codeO:Ob_d p' code.val:=(ordered_pair_ob Z pp).2
  have po':Ob_d q p':=ob_pair_l Z q po (oa_bracket_l.mp (ha_oa_l code.property)) pp
  have so':Ob_d p' S:=ob_trans_l Z prev so
  have do'':Ob_d p' d:=ob_trans_l Z prev do'
  have good1:Good 1 S w d T0 p':=fun h=>good3 (vp_ambient_failure_monotone Z 2 S w d T0 p'
    (vp_ambient_failure_monotone Z 1 S w d T0 p' h))
  obtain ⟨Vstage,Vread,Vo,voteIff⟩:=vote_good_read Z E real ord xr deg pair so' do'' prev good1 space ct cr rank nwL naL asub codeO (ob_trans_l Z prev Ao)
  have Vlarge:=voteIff.mp vote
  obtain ⟨β,fc,tag,H,g,Eq,ba,fcr,tagSpec,Hrank,Hconst,gf,gread,Eqread,Eqlarge⟩:=
    normal_reduced Z E real ord xr deg pair so' do'' prev po' good3 space ct kL zk nwL naL iaL cr codeO rank asub
      ffL (ob_trans_l Z prev fo) DspaceL Vread Vlarge regL
  obtain ⟨β0,βa0,βEq⟩:=(j.full α β).mp ba
  have βc0:(hb_model_l Z p).mem β0 F.c0:=F.co.transitive α (na.bound_l ia).2 β0 βa0
  obtain ⟨m,b,mw,bf,end'⟩:=ZF.fseq_end_exists_l I0 V F.wo nw (fn0_function_l (ZF.modelsKP V) na) βc0
  have endRead:=end'
  obtain ⟨m',n',decomp⟩:=endRead
  have nEq:=decomp.prefix_sequence.2.2.2.eq V.1 (fn0_function_l (ZF.modelsKP V) na).2.1
  subst n'
  have mEq:=decomp.source.2.2.2.eq V.1 bf.2.1
  subst m'
  have succ:(hb_model_l Z p).SuccessorOf m n:=decomp.length_successor
  have ab:(hb_model_l Z p).MemberSubset a b:=Fseq_end_d.subset_l I0 end'
  have nb:Rd_entry_d n β0 b:=decomp.last_value
  have bfn:=fn0_of_function_l (ZF.modelsKP V) bf
  have mwL:(hb_model_l Z q).mem (j.map m) E.base.v:=F.wEq ▸ j.mem.mpr mw
  have bfnL:Fn0_d (j.map m) c (j.map b):=F.cEq ▸ imagefn.mp bfn
  have succL:(hb_model_l Z q).SuccessorOf (j.map m) (j.map n):=
    (image_successor_iff_l (ZF.modelsKP V) W.1 j.map j.inj j.full).mp succ
  have abL:(hb_model_l Z q).MemberSubset (j.map a) (j.map b):=(image_subset_iff_l j.map j.inj j.full).mpr ab
  have nbL:Rd_entry_d (j.map n) β (j.map b):=βEq ▸ (ent ..).mp nb
  have vZF:(hb_model_l Z p).Models ZF:=V
  have vKP:=ZF.modelsKP vZF
  obtainₛ B,Br:=⟪s∈F.small | Fn0_d(m,F.k0,s)∧En_graph_d(n,F.k0,A,f,s)⟫
  have Bpow:(hb_model_l Z p).mem B F.pow:=(F.power B).mpr (fun s sB=>((Br s).mp sB).1)
  have BRead s:(hb_model_l Z p).mem s B↔Fn0_d m F.k0 s∧En_graph_d n F.k0 A f s:=
    (Br s).trans ⟨And.right,fun ⟨sf,gr⟩=>⟨(F.smallSpec s).mpr ⟨m,mw,fn0_function_l vKP sf⟩,sf,gr⟩⟩
  have Yread s:(hb_model_l Z q).mem s (j.map B)↔Fn0_d (j.map m) E.base.T.κ s∧En_graph_d (j.map n) E.base.T.κ (j.map A) (j.map f) s:=by
    constructor
    · intro sB
      obtain ⟨s0,sB0,rfl⟩:=(j.full B s).mp sB
      obtain ⟨sf,t,tA,ts,x,xκ,tx,nx⟩:=(BRead s0).mp sB0
      exact ⟨F.kEq ▸ imagefn.mp sf,j.map t,j.mem.mpr tA,(image_subset_iff_l j.map j.inj j.full).mpr ts,
        j.map x,F.kEq ▸ j.mem.mpr xκ,(ent ..).mp tx,(ent ..).mp nx⟩
    · rintro ⟨sf,t,tA,ts,x,xκ,tx,nx⟩
      have ωL:(hb_model_l Z q).IsOmega (j.map F.w0):=F.wEq.symm ▸ E.base.real.1
      have all:=image_fseq_l V W j.map j.inj j.full F.wo ωL F.smallSpec
      obtain ⟨s0,ss,rfl⟩:=(j.full F.small s).mp ((all s).mpr ⟨j.map m,j.mem.mpr mw,fn0_function_l (ZF.modelsKP W) (F.kEq.symm ▸ sf)⟩)
      obtain ⟨t0,tA0,rfl⟩:=(j.full A t).mp tA
      obtain ⟨x0,xκ0,rfl⟩:=(j.full F.k0 x).mp (F.kEq.symm ▸ xκ)
      exact j.mem.mpr ((BRead s0).mpr ⟨imagefn.mpr (F.kEq.symm ▸ sf),t0,tA0,(image_subset_iff_l j.map j.inj j.full).mp ts,
        x0,xκ0,(ent ..).mpr tx,(ent ..).mpr nx⟩)
  have bo:Ob_d p (j.map b).val:=oa_bracket_l.mp (ha_oa_l b.property)
  have Bo:Ob_d p (j.map B).val:=oa_bracket_l.mp (ha_oa_l B.property)
  obtain ⟨FB,codeB,pB,br,brank,bsub,pb,gB⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct zc mwL bfnL bo 3 good
  have prevB:Ob_d pB p:=(ordered_pair_ob Z pb).1
  have codeBO:Ob_d pB codeB.val:=(ordered_pair_ob Z pb).2
  have soB:=ob_trans_l Z prevB so
  have doB:=ob_trans_l Z prevB do'
  have gB1:Good 1 S w d T0 pB:=fun h=>gB (vp_ambient_failure_monotone Z 2 S w d T0 pB (vp_ambient_failure_monotone Z 1 S w d T0 pB h))
  obtain ⟨Vb,Vbread,Vbo,VbIff⟩:=vote_good_read Z E real ord xr deg pair soB doB prevB gB1 space ct br brank mwL bfnL bsub codeBO (ob_trans_l Z prevB Bo)
  obtain ⟨Pay,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair soB doB prevB gB1 space ct Vbo
  have VbLarge:=normal_append_votes Z E ct nwL mwL succL naL iaL bfnL abL nbL cr rank asub br brank bsub
    ffL DspaceL Vread Vlarge regL fcr tagSpec Hrank Hconst gf gread Eqread Eqlarge Yread Vbread pay det
  have voteB:=VbIff.mpr VbLarge
  have bs:(hb_model_l Z p).mem b F.sup:=(F.supSpec b).mpr ⟨m,mw,bf⟩
  obtain ⟨Ub,bUb⟩:=(F.dom b).mp bs
  have rowB:=vote_family_row_read C F.fam ((ent ..).mp bUb) bfnL
  have inUb:(hb_model_l Z p).mem B Ub:=j.mem.mp ((rowB (j.map B)).mpr ⟨j.mem.mpr Bpow,fun s sb=>((Yread s).mp sb).1,voteB⟩)
  exact ⟨m,b,Ub,β0,B,mw,succ,bfn,ab,nb,βa0,bUb,inUb,fun s sB=>((BRead s).mp sB).2⟩
end
#print axioms actual_vote_normal
end UltimateL.RouteCol.LCFD
