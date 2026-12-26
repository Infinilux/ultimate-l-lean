import ColumnZhuPrefixState
import YesMetaZFC.SetTheory.Pmax.Prep.WoodinSemiproperNiceSet
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 7000000
variable {w η C A : M.Domain}{Φ:List Lr_formula}

/-- The trivial finite product is not an assumed first state:
its literal ground singleton and order lie in the fixed HF
carrier and hence have an actual bounded birth. -/
theorem zhu_zero_initial_prefix (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L P R:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {HF:M.Domain}(hf:V_d I w HF)(hfX:M.mem HF S.X)
    (prod:Fp_product_d Z w η P R):
    ∃n H,ZhuPrefixRow CM w η S.X S.W0 S.F0 n H:=by
  obtain ⟨o,empty,ow⟩:=hw.1.1
  obtain ⟨P0,R0,b,st⟩:=prod.stage_l Z hw ow fn
  have po p (hp:M.mem p P0):p=o:=by
    have pa:=(st.stage.conditions p).mp hp
    apply Z.1.eq_of_same_members
    intro x
    exact ⟨fun hx=>by
      obtain ⟨i,s,ip⟩:=pa.function.1 x hx
      exact (empty i ((pa.domain i).mpr ⟨s,x,ip,hx⟩)).elim,
      fun hx=>(empty x hx).elim⟩
  have bo:=po b st.member
  have op:M.mem o P0:=bo ▸ st.member
  have ps:M.IsSingletonOf P0 o:=fun p=>⟨po p,fun eq=>eq.symm ▸ op⟩
  obtain ⟨r,rp,rr⟩:=(bo ▸ st.top b st.member : Entry_d M o o R0)
  have rs:M.IsSingletonOf R0 r:=by
    intro s
    constructor
    · intro sr
      obtain ⟨x,y,xy⟩:=st.relation s sr
      have ent:Entry_d M x y R0:=⟨s,xy,sr⟩
      obtain ⟨xp,yp,_⟩:=(st.stage.order x y).mp ent
      have xy':KPair_d M s o o:=by rw [po x xp,po y yp] at xy; exact xy
      exact kpair_unique_l M Z.1 xy' rp
    · intro eq
      exact eq.symm ▸ rr
  have lim:=hw.isLimitOrdinal K
  have oh:=ZF.v_ordinal_mem_l I Z hf ow
  have rh:=ZF.v_kpair_mem_l Z lim hf oh oh rp
  have ph:=lcoll_v_singleton_mem_l Z hf lim oh ps
  have sh:=lcoll_v_singleton_mem_l Z hf lim rh rs
  have hfs:=ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem S.omegaIn hfX
    (ZFC.v_omega_countable_l CM hw hf)
  obtain ⟨p,pw,pe⟩:=S.F0iso.function.2.1 P0 (hfs _ ph)
  obtain ⟨r0,rw,re⟩:=S.F0iso.function.2.1 R0 (hfs _ sh)
  have pf:P0=p:=mc_fixed_transitive_l (ZF.models_kpi_l Z) (v_transitive_l I hf) hfs ph ((S.F0read P0 p).mp pe).2
  have rf:R0=r0:=mc_fixed_transitive_l (ZF.models_kpi_l Z) (v_transitive_l I hf) hfs sh ((S.F0read R0 r0).mp re).2
  subst p
  subst r0
  have gen:Gset_d P0 R0 P0 S.W0 P0:=by
    refine ⟨fun p hp=>⟨hp,fun eq=>KP.mem_irrefl_d K P0 (eq ▸ hp)⟩,⟨o,op⟩,
      fun _ _ _ h _=>h,?_,?_⟩
    · intro p q hp hq
      rw [po p hp,po q hq]
      exact ⟨o,op,⟨r,rp,rr⟩,⟨r,rp,rr⟩⟩
    · intro p hp D _ dense
      obtain ⟨q,qd,qt⟩:=dense p ⟨hp,fun eq=>KP.mem_irrefl_d K P0 (eq ▸ hp), (st.stage.order p p).mpr ⟨hp,hp,Fp_le_d.refl_l I p⟩⟩
      exact ⟨q,qd.1,qt⟩
  obtain ⟨i,is,iw⟩:=hw.1.2 o ow
  obtain ⟨j,js,jw⟩:=hw.1.2 i iw
  obtain ⟨si⟩:=S.stages o ow
  obtain ⟨sj⟩:=S.stages i iw
  obtain ⟨sk⟩:=S.stages j jw
  obtain ⟨B⟩:=zhu_actual_low_stage CM S hw jw si sj sk
    (inc o i si.delta sj.delta is si.edge sj.edge) (inc i j sj.delta sk.delta js sj.edge sk.edge)
    (woodin i sj.delta sj.edge) (woodin j sk.delta sk.edge)
  obtain ⟨ω',_,hω,wδ,_,_,_,_⟩:=woodin i sj.delta sj.edge
  have ww:w=ω':=hw.eq_l Z.1 hω
  have pV:=v_transitive_l I sj.rank HF (ZF.v_mem_l I Z hf sj.rank (ww.symm ▸ wδ)) P0 ph
  have pD: M.mem P0 B.D:=(S.F0iso.member P0 sj.rankSet P0 B.D pe B.rankEdge).mp pV
  have Yp: M.mem P0 B.data.base.Y:=(B.data.base.ground_filter CM).1 P0 pD
  exact ⟨o,P0,ow,zhu_low_stage_born CM ow iw is.predecessor_mem B Yp,P0,R0,b,P0,R0,st,pe,re,gen⟩
#print axioms zhu_zero_initial_prefix
end UltimateL.RouteCol
