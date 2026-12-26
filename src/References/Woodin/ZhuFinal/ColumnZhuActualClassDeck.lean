import ColumnZhuDeckDecodeImage
import ColumnZhuGroundClassCode
import ColumnZhuClassConstantValue
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 6500000

/-- Constant class values of the eleven deck members are exactly
literal images of actual original N members reconstructed from the
sole old invariant ordinal image code U. The generic real is not a
parameter in the decoder. -/
theorem zhu_actual_class_deck {w R θ z D b C μ P L:M.Domain}{H r:E.Domain}
    (data:ZhuDecodedGoodData Z w R θ z)
    (base:ZhuClassBase Z e w R data.base.S' D b C μ P L z H)
    (code:ZhuGroundClassCode Z w R data.base.S' D b C μ z)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a):
    ∃tsec fS fi T,ZhuLocalFrame R data.base.S' tsec∧FactorConst R data.base.S' fS∧
      (∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)∧
      ZhuClassValue Z e R data.base.S' z H fS (e.map code.U)∧
      ZhuClassValue Z e R data.base.S' z H fi r∧ZhuClassValue Z e R data.base.S' z H tsec T∧
      Seed (M:=E) (e.map code.U) r T∧
      (∀a,ZhuClassHas Z e R data.base.S' z H a↔La_d T a)∧
      ∃f:Fin 11→M.Domain,∃v:Fin 11→E.Domain,∃s:Fin 11→M.Domain,
      (∀i,FactorConst R ([w,data.base.kappa,data.base.P,data.base.Q,data.base.C,data.base.F,data.base.T,
        data.base.NP,data.base.one,data.base.cr,data.base.cd].get i) (f i))∧
      (∀i,ZhuClassValue Z e R data.base.S' z H (f i) (v i))∧(∀i,e.map (s i)=v i)∧
      ZhuDeckDecode Z code.U (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)∧
      ZhuDeckDecode ZE (e.map code.U) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)∧
      v 0=e.map w:=by
  obtain ⟨tsec,fS,fi,T,frm,fc,fic,cv,xv,tv,seed,id⟩:=zhu_ground_class_values Z ZE base code rr rd all
  let a:Fin 11→M.Domain:=fun i=>[w,data.base.kappa,data.base.P,data.base.Q,data.base.C,data.base.F,data.base.T,
      data.base.NP,data.base.one,data.base.cr,data.base.cd].get i
  have loc i y (yr:M.mem y R) U (su:Seed (M:=M) data.base.S' y U):La_d U (a i):=by
    obtain ⟨_,wh,kh,ph,qh,ch,fh,th,nh,oh,rh,dh⟩:=data.base.pins y U yr su
    exact Fin.cases (motive:=fun j:Fin 11=>La_d U (a j)) wh (Fin.cases kh (Fin.cases ph (Fin.cases qh (Fin.cases ch (Fin.cases fh (Fin.cases th (Fin.cases nh (Fin.cases oh (Fin.cases rh (Fin.cases dh (fun i=>i.elim0))))))))))) i
  obtain ⟨f,v,cons,vals⟩:=zhu_constant_class_deck Z ZE base a loc
  let fs:Fin 12→M.Domain:=Fin.cases fS f
  let vs:Fin 12→E.Domain:=Fin.cases (e.map code.U) v
  have cls:∀i,ZhuClassValue Z e R data.base.S' z H (fs i) (vs i):=Fin.cases cv vals
  have sec i:=zhu_class_value_section Z (cls i)
  obtain ⟨p,pg⟩:=base.gen.inhabited
  have large:GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth zhuDeckDecode12 tsec fs):=by
    refine ⟨p,pg,?_⟩
    intro y yp
    have yr:=((base.pc p).mp (base.gen.proper p pg).1).1 y yp
    obtain ⟨U,dt,tf,tr⟩:=zhu_local_frame_at Z frm yr
    have su:=frm.read y U dt
    obtain ⟨u,ur,yes⟩:=data.localDeck y U su
    have lc i v (dv:Rd_entry_d y v (fs i)):ZhuLocal data.base.S' y v:=by
      obtain ⟨V,fn,l⟩:=sec i
      exact l y v dv
    have ent (i:Fin 12):Rd_entry_d y (u i).val (fs i):=by
      refine Fin.cases ?_ (fun j=>?_) i
      · exact (ur 0).symm▸(factor_const_read Z fc y _).mpr ⟨yr,rfl⟩
      · exact (ur j.succ).symm▸(factor_const_read Z (cons j) y _).mpr ⟨yr,rfl⟩
    exact (zhu_local_truth_read Z zhuDeckDecode12_closed frm.read tf dt lc tr).mpr
      ⟨u,ent,(zhuDeckDecode12_read (la_model_zf_l U Z su.transitive) _).mpr yes⟩
  obtain ⟨su,iff'⟩:=zhu_class_relative_truth Z ZE base frm all fc fic cv xv tv zhuDeckDecode12 zhuDeckDecode12_closed fs vs cls
  obtain ⟨u,ur,yes⟩:=iff'.mp large
  let N:=relativeModel ZE T
  let W:=la_model_zf_l T ZE su.transitive
  let j:=la_inner_l ZE su.transitive
  let i:FullMap N E:=⟨Subtype.val,j.inj,j.full⟩
  have oa:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧i.map a₀=a:=fun a oa=>
    ⟨⟨a,la_ordinal_l T (ZF.models_kpi_l ZE) su.transitive oa⟩,
      (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP ZE) i.map i.inj i.full).mpr oa,rfl⟩
  have locDec:= (zhuDeckDecode12_read W _).mp yes
  have moved:=zhu_deck_decode_image W ZE i oa locDec
  have decE:ZhuDeckDecode ZE (e.map code.U) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10):=by
    change ZhuDeckDecode ZE (vs 0) (vs 1) (vs 2) (vs 3) (vs 4) (vs 5)
      (vs 6) (vs 7) (vs 8) (vs 9) (vs 10) (vs 11)
    exact (ur 0)▸(ur 1)▸(ur 2)▸(ur 3)▸(ur 4)▸(ur 5)▸(ur 6)▸(ur 7)▸(ur 8)▸(ur 9)▸(ur 10)▸(ur 11)▸moved
  obtain ⟨s,eq,decM⟩:=zhu_deck_decode_down Z ZE e all decE
  have hwv:E.IsOmega (v 0):=by obtain ⟨_,_,_,hw,_,_,_,_,_,_,_,_⟩:=decE; exact hw
  have hwe:=image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) base.real.1
  have veq:(fun i:Fin 11=>[v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10].get i)=v:=by
    funext i
    exact Fin.cases (motive:=fun j:Fin 11=>[v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10].get j=v j) rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))))) i
  exact ⟨tsec,fS,fi,T,frm,fc,fic,cv,xv,tv,seed,id,f,v,s,cons,vals,fun i=>(eq i).trans (congrFun veq i),decM,decE,hwv.eq_l ZE.1 hwe⟩

#print axioms zhu_actual_class_deck
end UltimateL.RouteCol
