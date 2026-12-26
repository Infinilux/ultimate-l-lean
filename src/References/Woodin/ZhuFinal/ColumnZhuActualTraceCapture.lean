import ColumnZhuFactorTraceRead
import ColumnZhuFactorActualCollapse
import ColumnZhuFixedOrdinalFactor
import ColumnZhuFactorCodeImage
import ColumnZhuFactorOmegaAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3000000

/-- Actual Zhu 2017 p5 trace-capture, with one fixed ground S-infinity code, in every
genuine positive generic extension. The resulting set is constructible
from that code and the literal generic real, and has exactly A as its
trace on the old reals. No assumption of an external well-founded model. -/
theorem zhu_actual_trace_capture (e : FullMap M E)
    {w R S A c o γ Y I δ k U P L D b C μ G q : M.Domain} {H r : E.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (data:ZhuDegreeData Z R D b C) (ul:Maximal_d (ℳ:=M) D μ) (cc:Cc_d w D μ)
    (cone:ZhuConeMeasure (M:=M) D C μ)
    (low:∀y x d e,M.mem y R→M.mem x R→Rd_entry_d y d b→Rd_entry_d x e b→Rd_entry_d d e C→RelLe S y x)
    (ord : ∀ a,M.mem a S→M.IsOrdinal a) (og : M.mem o γ) (oe : ∀y,¬M.mem y o)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (cr : M.mem c R)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ ZhuPositive (M:=M) b D C p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (space : M.IsFunctionSpace J Y R γ) (od : M.IsOrdinal δ)
    (inv : ∀f,M.mem f I ↔ M.mem f Y ∧ ZhuInvariant (M:=M) b f)
    (kf : M.IsSetFunctionFromTo J k I δ) (konto : M.IsSetSurjectiveOnto J k I δ)
    (gspace:M.IsFunctionSpace J G D γ) (qf:M.IsSetFunctionFromTo J q G δ)
    (qr:∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
      (a=c↔Rp_eq_d γ μ h t)∧
      (M.mem a c↔∃B,M.mem B μ∧∀d,M.mem d B→Rq_point_d γ h t d))
    (kr:∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c)
    (code : ZhuCodeImage (M:=M) b D C S I δ k U)
    (rr : E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
        ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x)
    (capture : ∀ x T d a,M.mem x R → RelLe S c x → Seed (M:=M) S x T → RelDegree R S x d →
      (∀y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d T a) :
    ∃ a,(∀ T,Seed (M:=E) (e.map U) r T→La_d T a) ∧
      (∀ y,M.mem y R→(E.mem (e.map y) a ↔ M.mem y A)) := by
  have body:=zhu_positive_body_law Z data pc order gen
  have hits (y:M.Domain) (yr:M.mem y R):∃p,E.mem (e.map p) H∧∀x,M.mem x p→RelLe S y x:=by
    obtain ⟨d,dd,yd⟩:=data.map.2.2 y yr
    obtain ⟨p,pg,pcone⟩:=zhu_generic_hits_cone Z data dd pc order gen
    refine ⟨p,pg,fun x xp=>?_⟩
    obtain ⟨v,vd,xv,dv⟩:=pcone x xp
    exact low y x d v yr (body.sub p (gen.proper p pg).1 x xp) yd xv dv
  obtain ⟨η,V,F,X,src⟩ := factor_trace_source Z real ord oγ wg sg oe capture
  obtain ⟨ft,fa,fb,tx,ax,bx,dat⟩ := src.section_data
  obtain ⟨Q,C,T,B,h,quo,iso⟩ := zhu_positive_factor_actual_collapse Z ZE e real dc data ul cc cone ord src.rank src.nonzero
    pc order hsub gen src.sections src.carrier src.trans src.zero ⟨ft,tx⟩
  have read := factor_collapse_read ZE e quo iso
  have trV := v_transitive_l J src.rank
  have γV : M.MemberSubset γ V := fun a ag=>trV γ src.consts.2.1 a ag
  have YX := factor_ordinal_sections Z oγ γV src.sections src.carrier space
  obtain ⟨Qr,ordδ,rf,rs,rk,rankread⟩ := zhu_fixed_ordinal_factor Z ZE e data ul cone pc order hsub gen
    space oγ ⟨o,og⟩ od inv kf konto gspace qf qr kr
  obtain ⟨fS,SX,Sconst⟩ := factor_constant_section Z src.consts.1 src.sections src.carrier
    (fun x xr T seed=>seed.contains_left Z)
  obtain ⟨fγ,γX,γconst⟩ := factor_constant_section Z src.consts.2.1 src.sections src.carrier
    (fun x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oγ)
  obtain ⟨fw,wX,wconst⟩ := factor_constant_section Z src.consts.2.2.1 src.sections src.carrier
    (fun x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K))
  obtain ⟨D,df,dconst⟩ := factor_const_table Z (fun a aw=>trV w src.consts.2.2.1 a aw)
    src.sections src.carrier (fun a aw x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z)
      seed.transitive ((real.1.isOrdinal K).mem aw))
  obtain ⟨fi,iX,id⟩ := factor_identity_section Z src.consts.2.2.2.2 src.sections src.carrier
  obtain ⟨s,sB,sv⟩ := read.total fS SX
  obtain ⟨d,dB,dv⟩ := read.total fγ γX
  obtain ⟨W,WB,wv⟩ := read.total fw wX
  obtain ⟨r',rB,iv⟩ := read.total fi iX
  obtain ⟨t,tB,tv⟩ := read.total ft tx
  obtain ⟨a,aB,av⟩ := read.total fa ax
  obtain ⟨b,bB,bv⟩ := read.total fb bx
  have Ssame := zhu_factor_code_image Z ZE e real data ul cone body pc order gen src.sections space oγ og YX sg read sv Sconst
    ordδ rf rs rankread inv konto rk code
  subst s
  have Dsame := zhu_factor_const_ordinal_image Z ZE e real body gen src.sections space oγ og YX read dv γconst ordδ rf rs rankread
  subst d
  obtain ⟨Wsame,nvals⟩ := zhu_factor_omega_alignment Z ZE e real (real.1.isOrdinal K) body gen
    (fun f p pg cover=> zhu_generic_countable_section Z data ul cc cone pc order gen (f:=f) (p:=p) pg cover) read wv wconst df dconst
  subst W
  obtain ⟨p,pg⟩ := gen.inhabited
  have sub p (pg : E.mem (e.map p) H) := ((pc p).mp (gen.proper p pg).1).1
  obtain ⟨ir,idigs⟩ := zhu_factor_baire_value Z ZE e real ord body order gen src.sections src.carrier src.trans src.zero
    read wv wconst df dconst nvals iv pg (fun x y xp xy=>((id x y).mp xy).2.symm ▸ sub p pg x xp)
  have rsame := zhu_factor_identity_real Z ZE e real body gen id read ir idigs rr rd
  subst r'
  refine ⟨a,zhu_factor_trace_certificate Z ZE e real ord body order gen src read sv Sconst iv id dv γconst tv av bv dat ordδ,?_⟩
  intro y yr
  obtain ⟨g,gX,gh⟩ := factor_real_section Z (src.consts.2.2.2.2 y yr) src.consts.2.2.2.1 (Structure.IsOrdinal.of_no_members oe)
    src.sections src.carrier
  obtain ⟨v,vB,gv⟩ := read.total g gX
  obtain ⟨q,qg,hit⟩ := hits y yr
  have gg x (xq : M.mem x q) := gh x (sub q qg x xq) (hit x xq)
  obtain ⟨vr,vdigs⟩ := zhu_factor_baire_value Z ZE e real ord body order gen src.sections src.carrier src.trans src.zero read
    wv wconst df dconst nvals gv qg (fun x z xq xz=>by
      have eq := (fn0_function_l K ((src.sections g).mp gX).1).1.2 x z y xz (gg x xq)
      exact eq.symm ▸ yr)
  have vsame := zhu_factor_old_real_equal Z ZE e real body order gen src.sections gX yr qg gg read vr vdigs
  subst v
  exact zhu_factor_trace_read Z e real cr yr body order gen hits src.sections tx bx read gv av gh
    (fun x t' a' b' xt xa xb=>(dat x t' a' b' xt xa xb).2.1)
#print axioms zhu_actual_trace_capture
end UltimateL.RouteCol
