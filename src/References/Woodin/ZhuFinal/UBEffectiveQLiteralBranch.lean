import UBEffectiveQLiteralReal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5500000

include Z ZE in
/-- Genuine paired analytic branch at every accepted Q condition.
Only the reflected finite old-real density facts and the actual
Q generic are consumed. -/
theorem eff_Q_literal_generic_branch (e:FullMap M E)
    {w R H F NP Q V T:M.Domain}{G r:E.Domain}
    (hw:M.IsOmega w)(dc:Dc_d JE (e.map w))
    (typed:∀y,M.mem y R→M.IsSetFunctionFromTo J y w w)
    (np:Npair_d J w NP)(ne:∃c,M.mem c R)(space:Fseq_space_d J w w F)
    (tests:EffQDenseTests Z w R H F NP Q V)
    (qr:∀T,M.mem T Q→EffAnalyticOnly Z w R H F NP T)
    (order:∀T U,Rd_entry_d T U V↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F NP T U)
    (gs:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G))
    (rf:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (votes:∀i v,Rd_entry_d (e.map i) (e.map v) r↔∃T,E.mem (e.map T) G∧EffDigitVote Z w R F NP T i v)
    (tg:E.mem (e.map T) G):
    ∃x t,E.IsSetFunctionFromTo JE x (e.map w) (e.map w)∧
      E.IsSetFunctionFromTo JE t (e.map w) (e.map w)∧Rp_d JE (e.map NP) r x t∧Branch_d (e.map F) (e.map T) t:=by
  let W:=e.map w
  let RR:=e.map R
  let FF:=e.map F
  let N:=e.map NP
  let T0:=e.map T
  have hw':=image_omega_kp_l e.map e.inj e.full Z KE hw
  have tq: M.mem T Q:= (gen.proper T tg).1
  obtainₛ B,br:=⟪s∈FF | ∃U∈G,∀y∈RR,(∃x∈RR,∃t∈RR,Rp_d(N,y,x,t)∧branch_sat_l(FF,U,t))→
      ∃x∈RR,∃t∈RR,Rp_d(N,y,x,t)∧branch_sat_l(FF,T0,t)∧s⊆t⟫ using JE
  have row s U (sf:M.mem s F)(ug:E.mem (e.map U) G)(good:EffQPrefixGood Z R F NP T s U):E.mem (e.map s) B:=
    (br (e.map s)).mpr ⟨e.mem.mpr sf,e.map U,ug,(eff_q_prefix_image Z ZE e typed np).mp good⟩
  have pick s (sb:E.mem s B):∃s0 U,e.map s0=s∧M.mem s0 F∧E.mem (e.map U) G∧EffQPrefixGood Z R F NP T s0 U:=by
    obtain ⟨sf,U,ug,yes⟩:=(br s).mp sb
    obtain ⟨s0,sf0,rfl⟩:=(e.full F s).mp sf
    obtain ⟨U0,uq0,rfl⟩:=(e.full Q U).mp (gs U ug)
    exact ⟨s0,U0,rfl,sf0,ug,(eff_q_prefix_image Z ZE e typed np).mpr yes⟩
  have tree:Tree_d FF B:=by
    refine ⟨fun s sb=>((br s).mp sb).1,?_⟩
    intro s sb t tf ts
    obtain ⟨s0,U,rfl,sf,ug,yes⟩:=pick s sb
    obtain ⟨t0,tf0,rfl⟩:=(e.full F t).mp tf
    have sub:M.MemberSubset t0 s0:=(image_subset_iff_l e.map e.inj e.full).mp ts
    exact row t0 U tf0 ug (fun y yr hit=>by
      obtain ⟨x,xr,t,tr,rp,bt,st⟩:=yes y yr hit
      exact ⟨x,xr,t,tr,rp,bt,fun a am=>st a (sub a am)⟩)
  obtain ⟨o,oe,ow⟩:=hw.1.1
  have of':M.mem o F:=(space o).mpr ⟨o,ow,ds_empty_fun_l J oe⟩
  have empty:EffQPrefixGood Z R F NP T o T:=by
    intro y yr hit
    obtain ⟨x,xr,t,tr,rp,bt⟩:=hit
    exact ⟨x,xr,t,tr,rp,bt,fun a ha=>(oe a ha).elim⟩
  have bn:∃s,E.mem s B:=⟨e.map o,row o T of' tg empty⟩
  have next s (sb:E.mem s B):∃t,E.mem t B∧Step_d JE W s t:=by
    obtain ⟨s0,U,rfl,sf,ug,yes⟩:=pick s sb
    obtain ⟨B0,t,bg,tf,step,good⟩:=eff_Q_hit_next Z tests order gen tq sf ug yes
    exact ⟨e.map t,row t B0 tf bg good,(eff_q_step_image Z ZE e hw space sf tf).mp step⟩
  have fs:=image_fseq_l Z ZE e.map e.inj e.full hw hw' space
  obtain ⟨t,tf,tb⟩:=tree_pruned_dc_l JE ZE hw' dc fs tree bn next
  have tT:Branch_d FF T0 t:=by
    intro s sf st
    obtain ⟨s0,U,rfl,sf0,ug,yes⟩:=pick s (tb s sf st)
    obtain ⟨c,cr⟩:=ne
    obtain ⟨a,ar,hit,_⟩:=(qr U (gen.proper U ug).1).2 c cr
    obtain ⟨x,xr,t0,tr,rp,bt,ss⟩:=yes a ar hit
    exact e.mem.mpr (bt s0 sf0 ss)
  have np':=vp_npair_image ZE Z e np
  obtain ⟨y,x,yf,xf,rp⟩:=rp_decode_l JE ZE np' tf
  have eqyr:y=r:=by
    apply yf.1.1.eq_of_pairMember_iff ZE.1 rf.1.1
    intro i v
    have compare {i v:E.Domain}(iv:Rd_entry_d i v r):Rd_entry_d i v y:=by
      obtain ⟨i0,iw,rfl⟩:=(e.full w i).mp (rf.input_mem_of_pairMember iv)
      obtain ⟨v0,vw,rfl⟩:=(e.full w v).mp (rf.output_mem_of_pairMember iv)
      obtain ⟨p,pg,hit⟩:=(votes i0 v0).mp iv
      obtain ⟨m,succ,mw⟩:=hw.1.2 i0 iw
      obtain ⟨s,sfn,cut,_⟩:=ds_prefix_l JE ZE hw' tf (e.mem.mpr mw)
      have sf:E.mem s FF:=(fs s).mpr ⟨e.map m,e.mem.mpr mw,sfn⟩
      have st:E.MemberSubset s t:=(ds_restrict_iff_l JE sfn tf.1).mp cut
      obtain ⟨s0,q,rfl,sf0,qg,good⟩:=pick s (tb s sf st)
      obtain ⟨u,ug,up,uq⟩:=gen.directed p q pg qg
      obtain ⟨c,cr⟩:=ne
      obtain ⟨a,ar,au,_⟩:=(qr u (gen.proper u ug).1).2 c cr
      have ap:=((order u p).mp up).2.2 a ar au
      have aq:=((order u q).mp uq).2.2 a ar au
      have av:=hit.2.2 a ar ap
      obtain ⟨b0,bR,t0,tr,rp0,bt0,st0⟩:=good a ar aq
      obtain ⟨k,kw,ik⟩:=sfn.2.2 (e.map i0) (e.mem.mpr succ.predecessor_mem)
      have ikt:Rd_entry_d (e.map i0) k t:=by
        obtain ⟨z,zp,zs⟩:=ik
        exact ⟨z,zp,st z zs⟩
      have ikt0:Rd_entry_d (e.map i0) k (e.map t0):=by
        obtain ⟨z,zp,zs⟩:=ik
        exact ⟨z,zp,(image_subset_iff_l e.map e.inj e.full).mpr st0 z zs⟩
      have rpi:=vp_rp_image ZE Z e np (typed a ar) (typed b0 bR) rp0
      obtain ⟨a1,b1,ia,ib,ab⟩:=(rpi.2 _ _).mp ikt0
      obtain ⟨a2,b2,iy,ix,ab'⟩:=(rp.2 _ _).mp ikt
      have ev:=np_injective_l JE np' ab ab'
      have av':Rd_entry_d (e.map i0) (e.map v0) (e.map a):=(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 _ _ _).mp av
      have eq:=(image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full (typed a ar)).1.2 _ _ _ ia av'
      exact (ev.1.symm.trans eq) ▸ iy
    exact ⟨fun iy=>by
      obtain ⟨v',vw,iv⟩:=rf.2.2 i (yf.input_mem_of_pairMember iy)
      exact yf.1.2 i v' v (compare iv) iy ▸ iv,compare⟩
  exact ⟨x,t,xf,tf,eqyr ▸ rp,tT⟩

#print axioms eff_Q_literal_generic_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
