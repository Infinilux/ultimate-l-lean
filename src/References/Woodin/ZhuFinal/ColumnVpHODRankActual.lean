import ColumnVpRankChartOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000
structure VpHODRankModel {q : M.Domain} (b : VpHODRankInputs Z q) where
  κ : (hb_model_l Z q).Domain
  B : (hb_model_l Z q).Domain
  P : (hb_model_l Z q).Domain
  F : (hb_model_l Z q).Domain
  D : (hb_model_l Z q).Domain

def VpHODRankModel.Valid {q : M.Domain} {b : VpHODRankInputs Z q}
    (m : VpHODRankModel Z b) (code : (hb_model_l Z q).Domain) : Prop :=
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  VpRankBase (M:=N) b.w b.R b.T b.Q b.G b.J b.H b.Pω m.B∧
  VpPayloadTable (M:=N) b.A code b.θ m.P∧
  N.IsRecursiveSequence J (VpGrowStep (M:=N) m.B m.P) m.F b.θ∧
  N.IsInfiniteCardinal J b.w m.κ∧N.mem m.κ b.θ∧N.mem m.B m.D∧
  N.TransitiveSet m.D∧Rd_closed_d m.D∧
  (∀x,N.mem x m.D↔∃α Y,Rd_entry_d α Y m.F∧N.mem x Y)∧
  (∀x,N.mem x m.D→∃U,N.mem U m.D∧N.TransitiveSet U∧N.mem x U)∧
  (∀a,N.IsOrdinal a→(N.mem a m.D↔N.mem a b.θ))∧
  (∀a Y,Rd_entry_d a Y m.F→N.TransitiveSet Y∧N.CardinalLessOrEqual J Y m.κ)∧
  ∃ne : Nonempty {x // N.mem x m.D},(rt_model_l m.D ne).Models KPi∧
    Sep_schema_d (rt_model_l m.D ne)∧
    (∀{n} (φ : BinarySchema n) (ρ : Env (rt_model_l m.D ne) n)
      (A : (rt_model_l m.D ne).Domain),
      (∀x,(rt_model_l m.D ne).mem x A→∃ y,φ.denote ρ x y)→
      ∃Y : (rt_model_l m.D ne).Domain,∀x,(rt_model_l m.D ne).mem x A→∃y,(rt_model_l m.D ne).mem y Y∧φ.denote ρ x y)∧
    (∃wd : N.mem b.w m.D,∃pd : N.mem b.Pω m.D,(rt_model_l m.D ne).IsPowerSetOf ⟨b.Pω,pd⟩ ⟨b.w,wd⟩)∧
    (∀L, (∀i,N.mem i b.w→∃y,N.mem y b.R∧Rd_entry_d i y L)→
      ∃V,N.mem V m.D∧N.IsSetFunctionFromTo J V b.w b.R∧∀i y,Rd_entry_d i y V→Rd_entry_d i y L)

theorem vp_hod_rank_model_actual {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {b : VpHODRankInputs Z q} (bvalid : b.Valid Z)
    (bo : Ob_d p b.w.val∧Ob_d p b.R.val∧Ob_d p b.θ.val∧Ob_d p b.A.val∧
      Ob_d p b.T.val∧Ob_d p b.Q.val∧Ob_d p b.G.val∧Ob_d p b.J.val∧Ob_d p b.H.val∧Ob_d p b.Pω.val)
    (code : (hb_model_l Z q).Domain) (co : Ob_d p code.val) :
    ∃m : VpHODRankModel Z b,m.Valid Z code∧Ob_d p m.B.val∧Ob_d p m.P.val∧Ob_d p m.F.val∧Ob_d p m.D.val := by
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let C := hb_model_zfc_l Z q
  obtain ⟨br,th,af,ad,rows,space,prod,inj,gprod,hinj,ps⟩ := bvalid
  obtain ⟨wo,ro,θo,ao,to,qo,go,jo,ho,po⟩ := bo
  obtain ⟨κ,inf,κθ,_,rc,_,_,counts,_⟩ := vp_hartogs_rank_parameters C br th
  obtain ⟨B,base,bc⟩ := vp_rank_base_exists C br inf rc space prod inj gprod hinj ps
  have bOD := vp_hod_rank_base_od Z real ord xr deg pair so do' ⟨wo,ro,to,qo,go,jo,ho,po⟩ base
  have bdata := base
  obtain ⟨bt,wb,rb,tb,qb,gb,jb,hb,pb,_⟩ := bdata
  obtain ⟨P,F,D,table,rec,bd,tr,cl,read,enc,ords,stages,model⟩ :=
    vp_rank_model_from_base C br th af ad rows prod inj ps code inf κθ rc counts bt bc wb rb qb jb pb
  have pOD := vp_hod_rank_payload_od Z real ord xr deg pair so do' ao co θo table
  have fOD := vp_hod_rank_chart_od Z real ord xr deg pair so do' bOD pOD θo rec
  have dOD := vp_hod_rank_union_od Z real ord xr deg pair so do' fOD read
  exact ⟨⟨κ,B,P,F,D⟩,⟨base,table,rec,inf,κθ,bd,tr,cl,read,enc,ords,stages,model⟩,bOD,pOD,fOD,dOD⟩

#print axioms vp_hod_rank_model_actual
end UltimateL.RouteCol
