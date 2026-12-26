import ColumnLCFDGXHODMeasure
import ColumnVpNormLocal
import ColumnVpHartogsRank
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate_rule lc_gs_seq := oc_seq_sat_l
set_predicate LCGSNumber / lcGSNumber_m (w T E) in M using Z,I,Z.1 :=
  ⟪(∀q∈E,∃s n,kpair0_sat_l(q,s,n))∧∀s n,rd_entry0_sat_l(s,n,E)↔s∈T∧lc_gs_seq(w,s,n)⟫

theorem local_gs_number_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B T:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (space:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (vo:Ob_d p v.val) (to':Ob_d p T.val):
    ∃E,Gs_number_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v T E∧Ob_d p E.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  obtain ⟨E,num⟩:=gs_number_exists_l J W br.1 space
  let ψ:UnarySchema 2:=⟨closedₛ lcGSNumber_m (.bound 1) (.bound 2) .newest⟩
  let ρ:Env N 2:=⟨fun i=>[v,T].get i,fun _=>v⟩
  refine ⟨E,num,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ (Fin.cases vo (Fin.cases to' (fun i=>i.elim0))) E
  intro E'
  have read:ψ.denote ρ E'↔LCGSNumber W v T E':=by
    simp only [ψ,ρ,schema_eval,lcGSNumber_sat_l W];rfl
  exact read.trans ⟨fun h=>vp_graph_eq_of_read W h.1 num.function.1.1.1 (fun x i=>(h.2 x i).trans (num.codes x i).symm),
    fun eq=>eq.symm ▸ ⟨num.function.1.1.1,num.codes⟩⟩

theorem local_gx_arithmetic_od {q p:M.Domain}
    {extra Ar J idx z o:(hb_model_l Z q).Domain}
    (arith:LCGXArithmetic (M:=hb_model_l Z q) extra Ar J idx z o)
    (ao:Ob_d p Ar.val) (jo:Ob_d p J.val) (io:Ob_d p idx.val) (zo:Ob_d p z.val) (oo:Ob_d p o.val):
    Ob_d p extra.val:=by
  let N:=hb_model_l Z q
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨a,b,c,ea,ab,bc,co⟩:=arith
  have cO:=ob_pair_l Z p zo oo (image_kpair_l e.map e.full co)
  have bO:=ob_pair_l Z p io cO (image_kpair_l e.map e.full bc)
  have aO:=ob_pair_l Z p jo bO (image_kpair_l e.map e.full ab)
  exact ob_pair_l Z p ao aO (image_kpair_l e.map e.full ea)

theorem local_program_packet_od {q p:M.Domain}
    {D w R θ A P a b t u extra:(hb_model_l Z q).Domain}
    (pack:LCProgramPacket (M:=hb_model_l Z q) D w R θ A P a b t u extra)
    (od:Ob_d p w.val∧Ob_d p R.val∧Ob_d p θ.val∧Ob_d p A.val∧Ob_d p P.val∧Ob_d p a.val∧Ob_d p b.val∧
      Ob_d p t.val∧Ob_d p u.val∧Ob_d p extra.val):Ob_d p D.val:=by
  let N:=hb_model_l Z q
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨wo,ro,θo,ao,po,aa,bo,to',uo,eo⟩:=od
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,k,k0,k1,k2,k3,k4,k5,k6,k7⟩:=pack
  have o7:=ob_pair_l Z p uo eo (image_kpair_l e.map e.full k7)
  have o6:=ob_pair_l Z p to' o7 (image_kpair_l e.map e.full k6)
  have o5:=ob_pair_l Z p bo o6 (image_kpair_l e.map e.full k5)
  have o4:=ob_pair_l Z p aa o5 (image_kpair_l e.map e.full k4)
  have o3:=ob_pair_l Z p po o4 (image_kpair_l e.map e.full k3)
  have o2:=ob_pair_l Z p ao o3 (image_kpair_l e.map e.full k2)
  have o1:=ob_pair_l Z p θo o2 (image_kpair_l e.map e.full k1)
  have o0:=ob_pair_l Z p ro o1 (image_kpair_l e.map e.full k0)
  exact ob_pair_l Z p wo o0 (image_kpair_l e.map e.full k)

noncomputable def gx_true_formula:Formula 1 4:=.imp (.mem (.bound 0) (.bound 0)) (.mem (.bound 0) (.bound 0))
theorem gx_true_closed:gx_true_formula.FreeClosed:=by simp [gx_true_formula,Definitional.Formula.FreeClosed]
theorem gx_true_read (ρ:Env M 4):Formula.satisfies ρ gx_true_formula:=by
  simp only [gx_true_formula,Formula.satisfies_imp_iff]
  exact fun h=>h

#print axioms local_gs_number_od
#print axioms local_gx_arithmetic_od
#print axioms local_program_packet_od
end UltimateL.RouteCol.LCFD
