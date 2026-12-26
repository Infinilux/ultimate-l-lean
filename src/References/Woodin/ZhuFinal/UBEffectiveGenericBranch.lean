import UBEffectivePrefixDense
import UBEffectiveAnalyticCommon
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
set_option maxHeartbeats 3500000

include Z ZE in
theorem eff_generic_analytic_branch (e:FullMap M E)
    {w R F N T idx D b C U P L B0:M.Domain}{H r:E.Domain}
    (real:Baire_d J w R)(hw:E.IsOmega (e.map w))(dc:Dc_d JE (e.map w))
    (space:Fseq_space_d J w w F)(num:Gs_number_d J w F idx)(np:Npair_d J w N)
    (B:ZhuDegreeData Z R D b C)(ul:Maximal_d (ℳ:=M) D U)(cc:Cc_d w D U)
    (cone:ZhuConeMeasure (M:=M) D C U)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (rf:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (read:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧
      ∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x)
    (body:EffAnalyticBody Z R F N T B0)(bg:E.mem (e.map B0) H):
    ∃x t,E.IsSetFunctionFromTo JE x (e.map w) (e.map w)∧
      E.IsSetFunctionFromTo JE t (e.map w) (e.map w)∧Rp_d JE (e.map N) r x t∧
      Branch_d (e.map F) (e.map T) t:=by
  obtain ⟨Kp,A,kf,kr⟩:=eff_prefix_table Z (R:=R) (F:=F) (N:=N) (T:=T)
  let F' := e.map F
  let Kp' := e.map Kp
  obtainₛ V,vr:=⟪s∈F' | ∃p∈H,rd_entry0_sat_l(s,p,Kp')⟫ using JE
  have vk:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
  have row s p (sp:Rd_entry_d s p Kp):
      E.mem (e.map s) V↔E.mem (e.map p) H:=by
    have sp':Rd_entry_d (e.map s) (e.map p) Kp':=(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 s p Kp).mp sp
    refine (vr (e.map s)).trans ⟨?_,?_⟩
    · rintro ⟨_,q,qh,sq⟩
      exact (vk.1.2 _ _ _ sq sp') ▸ qh
    · intro ph
      exact ⟨e.mem.mpr (kf.input_mem_of_pairMember sp),e.map p,ph,sp'⟩
  have pick s (sv:E.mem s V):∃s0 p,e.map s0=s∧Rd_entry_d s0 p Kp∧E.mem (e.map p) H:=by
    obtain ⟨sf,_,_,_⟩:=(vr s).mp sv
    obtain ⟨s0,s0F,es⟩:=(e.full F s).mp sf
    obtain ⟨p,pA,sp⟩:=kf.2.2 s0 s0F
    exact ⟨s0,p,es,sp,(row s0 p sp).mp (es.symm ▸ sv)⟩
  have tree:Tree_d F' V:=by
    refine ⟨fun s sv=>((vr s).mp sv).1,?_⟩
    intro s sv t tf ts
    obtain ⟨s0,p,rfl,sp,pg⟩:=pick s sv
    obtain ⟨t0,t0F,rfl⟩:=(e.full F t).mp tf
    obtain ⟨q,qA,tq⟩:=kf.2.2 t0 t0F
    have sub:=eff_prefix_mono Z ((kr t0 q).mp tq).2 ((kr s0 p).mp sp).2
      ((image_subset_iff_l e.map e.inj e.full).mp ts)
    exact (row t0 q tq).mpr (eff_positive_upward (M:=M) pc order gen pg sub (fun y yq=>((((kr t0 q).mp tq).2 y).mp yq).1))
  obtain ⟨z,ze,zw⟩:=real.1.1.1
  have zf:M.mem z F:=(space z).mpr ⟨z,zw,ds_empty_fun_l J ze⟩
  obtain ⟨p,pA,zp⟩:=kf.2.2 z zf
  have eq:p=B0:=by
    apply Z.1.eq_of_same_members
    intro y
    refine ⟨fun yp=>?_,fun yb=>?_⟩
    · obtain ⟨yr,x,xr,t,tr,rp,br,_⟩:=(((kr z p).mp zp).2 y).mp yp
      exact (body y).mpr ⟨yr,x,xr,t,tr,rp,br⟩
    · obtain ⟨yr,x,xr,t,tr,rp,br⟩:=(body y).mp yb
      exact (((kr z p).mp zp).2 y).mpr ⟨yr,x,xr,t,tr,rp,br,fun a az=>(ze a az).elim⟩
  have ne:∃s,E.mem s V:=⟨e.map z,(row z p zp).mpr (eq.symm ▸ bg)⟩
  have next s (sv:E.mem s V):∃u,E.mem u V∧Step_d JE (e.map w) s u:=by
    obtain ⟨s0,p,rfl,sp,pg⟩:=pick s sv
    obtain ⟨u,q,n,m,uf,uq,qg,nw,mw,sn,um,succ,su⟩:=
      eff_prefix_next Z real space num B ul cc cone pc order gen kf kr sp pg
    refine ⟨e.map u,(row u q uq).mpr qg,?_⟩
    have sn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sn
    have um' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full um
    exact (tree_step_iff_l JE ZE hw (e.mem.mpr nw) (e.mem.mpr mw) sn' um').mpr
      ⟨(image_successor_iff_l K ZE.1 e.map e.inj e.full).mp succ,(image_subset_iff_l e.map e.inj e.full).mpr su⟩
  have fs:=image_fseq_l Z ZE e.map e.inj e.full real.1 hw space
  obtain ⟨t,tf,tb⟩:=tree_pruned_dc_l JE ZE hw dc fs tree ne next
  have tT:Branch_d F' (e.map T) t:=by
    intro s sf st
    obtain ⟨s0,p,rfl,sp,pg⟩:=pick s (tb s sf st)
    obtain ⟨d,dd⟩:=B.nonempty
    obtain ⟨y,yp,_,_,_,_⟩:=((pc p).mp (gen.proper p pg).1).2 d dd
    obtain ⟨_,x,xr,t0,tr,rp,br,sub⟩:=(((kr s0 p).mp sp).2 y).mp yp
    exact e.mem.mpr (br s0 (kf.input_mem_of_pairMember sp) sub)
  have np':=vp_npair_image ZE Z e np
  obtain ⟨y,x,yf,xf,rp⟩:=rp_decode_l JE ZE np' tf
  have eqyr:y=r:=by
    apply yf.1.1.eq_of_pairMember_iff ZE.1 rf.1.1
    intro i v
    have compare {i v:E.Domain}(iv:Rd_entry_d i v r): Rd_entry_d i v y:=by
      obtain ⟨i0,iw,rfl⟩:=(e.full w i).mp (rf.input_mem_of_pairMember iv)
      obtain ⟨v0,vw,rfl⟩:=(e.full w v).mp (rf.output_mem_of_pairMember iv)
      obtain ⟨p,pg,hit⟩:=((read i0 v0).mp iv).2
      obtain ⟨m,succ,mw⟩:=real.1.1.2 i0 iw
      obtain ⟨s,sfn,cut,_⟩:=ds_prefix_l JE ZE hw tf (e.mem.mpr mw)
      have sf:E.mem s F':=(fs s).mpr ⟨e.map m,e.mem.mpr mw,sfn⟩
      have st:E.MemberSubset s t:=(ds_restrict_iff_l JE sfn tf.1).mp cut
      obtain ⟨s0,q,rfl,sq,qg⟩:=pick s (tb s sf st)
      obtain ⟨u,ug,up,uq⟩:=gen.directed p q pg qg
      obtain ⟨d,dd⟩:=B.nonempty
      obtain ⟨a,au,_,_,_,_⟩:=((pc u).mp (gen.proper u ug).1).2 d dd
      have ap:=((order u p).mp up).2.2 a au
      have aq:=((order u q).mp uq).2.2 a au
      have av:=hit a ap
      obtain ⟨ar,b0,br,t0,tr,rp0,bt0,st0⟩:=(((kr s0 q).mp sq).2 a).mp aq
      obtain ⟨k,kw,ik⟩:=sfn.2.2 (e.map i0) (e.mem.mpr succ.predecessor_mem)
      have ikt:Rd_entry_d (e.map i0) k t:=by
        obtain ⟨z,zp,zs⟩:=ik
        exact ⟨z,zp,st z zs⟩
      have ikt0:Rd_entry_d (e.map i0) k (e.map t0):=by
        obtain ⟨z,zp,zs⟩:=ik
        exact ⟨z,zp,(image_subset_iff_l e.map e.inj e.full).mpr st0 z zs⟩
      have rpi:=vp_rp_image ZE Z e np ((real.2 a).mp ar) ((real.2 b0).mp br) rp0
      obtain ⟨a1,b1,ia,ib,ab⟩:=(rpi.2 _ _).mp ikt0
      obtain ⟨a2,b2,iy,ix,ab'⟩:=(rp.2 _ _).mp ikt
      have ev:=np_injective_l JE np' ab ab'
      have av':Rd_entry_d (e.map i0) (e.map v0) (e.map a):=(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 _ _ _).mp av
      have eq:= (image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ((real.2 a).mp ar)).1.2 _ _ _ ia av'
      exact (ev.1.symm.trans eq) ▸ iy
    exact ⟨fun iy=>by
      obtain ⟨v',vw,iv⟩:=rf.2.2 i (yf.input_mem_of_pairMember iy)
      exact yf.1.2 i v' v (compare iv) iy ▸ iv,compare⟩
  exact ⟨x,t,xf,tf,eqyr ▸ rp,tT⟩

#print axioms eff_generic_analytic_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
