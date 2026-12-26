import ColumnLCFDActualVoteFamily
import ColumnLCFDSourceGXIntersection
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
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (src:LocalStrongSource Z q p S w d T0)
set_option maxHeartbeats 16000000 in
theorem source_actual_measurable {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (good:Good 1 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ):
    ∃κ:(hb_model_l Z p).Domain,(lcVoteHODMap Z po).map κ=src.T.κ∧Measurable_d IN κ:=by
  let j:=lcVoteHODMap Z po
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p) (src.hart.1.mem ct)
  have od:∀i:Fin 11,Ob_d p ([src.v,src.B,src.Ar,src.J,src.T.Q,src.T.H,c,src.T.len,src.Tfin,src.z,src.o].get i).val:=
    Fin.cases src.vo (Fin.cases src.bo (Fin.cases src.aro (Fin.cases src.jo (Fin.cases src.qo
      (Fin.cases src.ho (Fin.cases co (Fin.cases src.lenO (Fin.cases src.to' (Fin.cases src.zo (Fin.cases src.oo (fun i=>i.elim0)))))))))))
  obtain ⟨v0,len0,κ0,μ,v0w,v0ω,lenEq,lenOrd,ultra,cc,κEq,oκ,complete,np⟩:=
    local_gx_hod_ranked_measure Z real ord xr deg pair so do' po good space src.T src.vw src.dd src.tt src.real src.prod src.inj src.finite src.num
      src.packet src.arith src.zw src.ow src.ne ct src.trueReal (src.trueQuery c ct) src.ctx od src.io src.κO src.gcO src.ucO
      src.sc src.ff src.onto src.resp src.tags src.prog
      (strong_deck_instruction_old W src.pad ranked_child_formula ranked_child_closed
        (src.instrs (parameter_deck_formula ranked_child_formula ranked_child_closed) (parameter_deck_closed ranked_child_formula ranked_child_closed) (by simp [strong_tests])))
      (strong_deck_normal_old W src.pad gx_cover_formula gx_cover_closed
        (src.normals (parameter_deck_formula gx_cover_formula gx_cover_closed) (parameter_deck_closed gx_cover_formula gx_cover_closed) (by simp [strong_tests])))
      (strong_deck_instruction_old W src.pad counted_child_formula counted_child_closed
        (src.instrs (parameter_deck_formula counted_child_formula counted_child_closed) (parameter_deck_closed counted_child_formula counted_child_closed) (by simp [strong_tests])))
      (strong_deck_normal_old W src.pad clock_named_formula clock_named_closed
        (src.normals (parameter_deck_formula clock_named_formula clock_named_closed) (parameter_deck_closed clock_named_formula clock_named_closed) (by simp [strong_tests])))
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have lenM:M.IsOrdinal src.T.len.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (src.hart.1.mem src.T.lt)
  have κM:M.IsOrdinal src.T.κ.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (src.hart.1.mem src.T.kθ)
  have fM:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full src.clockInj.1
  have fh:Hb_d p src.Clock.val:=vp_od_graph_hb Z (ha_ordinal_l Z false p lenM) κM fM src.clockO
  let f0:(hb_model_l Z p).Domain:=⟨src.Clock.val,fh⟩
  have lEq:j.map len0=src.T.len:=Subtype.ext lenEq
  have kEq:j.map κ0=src.T.κ:=Subtype.ext κEq
  have fEq:j.map f0=src.Clock:=Subtype.ext rfl
  have fiN:(hb_model_l Z p).IsSetInjectionFromTo IN f0 len0 κ0:=by
    refine ⟨function_down W V j (show (hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) (j.map f0) (j.map len0) (j.map κ0) from by rw [fEq,lEq,kEq];exact src.clockInj.1),?_⟩
    intro a b c ac bc
    have ent1:Rd_entry_d (j.map a) (j.map c) src.Clock:=fEq ▸ (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp ac
    have ent2:Rd_entry_d (j.map b) (j.map c) src.Clock:=fEq ▸ (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp bc
    exact j.inj (src.clockInj.2 _ _ _ ent1 ent2)
  exact ⟨κ0,kEq,actual_clock_measurable (hb_model_zfc_l Z p) v0ω oκ ultra cc np complete fiN⟩
end
#print axioms source_actual_measurable
end UltimateL.RouteCol.LCFD




