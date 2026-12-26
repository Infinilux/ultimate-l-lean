import ColumnLCFDVoteFamilyHOD
import ColumnLCFDActualStrongSourceExt
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP V)

structure ActualVoteFamily (src:LocalStrongSource Z q p S w d T0) (po:Ob_d q p) (c:(hb_model_l Z q).Domain) where
  w0 : (hb_model_l Z p).Domain
  c0 : (hb_model_l Z p).Domain
  k0 : (hb_model_l Z p).Domain
  sup : (hb_model_l Z p).Domain
  small : (hb_model_l Z p).Domain
  pow : (hb_model_l Z p).Domain
  F : (hb_model_l Z p).Domain
  wo : (hb_model_l Z p).IsOmega w0
  co : (hb_model_l Z p).IsOrdinal c0
  ko : (hb_model_l Z p).IsOrdinal k0
  wEq : (lcVoteHODMap Z po).map w0=src.v
  cEq : (lcVoteHODMap Z po).map c0=c
  kEq : (lcVoteHODMap Z po).map k0=src.T.κ
  supSpec : Fseq_space_d I0 w0 c0 sup
  smallSpec : Fseq_space_d I0 w0 k0 small
  power : (hb_model_l Z p).IsPowerSetOf pow small
  fn : (hb_model_l Z p).IsSetFunction I0 F
  dom : (hb_model_l Z p).IsDomainOf I0 sup F
  fam : LCVoteFamily C src.D src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len
    src.Tfin src.z src.o src.T.κ ((lcVoteHODMap Z po).map sup)
    ((lcVoteHODMap Z po).map pow) ((lcVoteHODMap Z po).map F)

set_option maxHeartbeats 6000000 in
theorem actual_vote_family (src:LocalStrongSource Z q p S w d T0) {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ):
    Nonempty (ActualVoteFamily Z src po c):=by
  let j:=lcVoteHODMap Z po
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have oc:=src.hart.1.mem ct
  have ok:=src.hart.1.mem src.T.kθ
  have pull (a:(hb_model_l Z q).Domain) (oa:(hb_model_l Z q).IsOrdinal a): ∃ b:(hb_model_l Z p).Domain,j.map b=a∧(hb_model_l Z p).IsOrdinal b:=by
    have oM: M.IsOrdinal a.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp oa
    let b:(hb_model_l Z p).Domain:=⟨a.val,ha_ordinal_l Z false p oM⟩
    have eq:j.map b=a:=Subtype.ext rfl
    exact ⟨b,eq,(image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP V) (ZF.modelsKP W)).mpr (eq.symm ▸ oa)⟩
  obtain ⟨c0,ce,co⟩:=pull c oc
  obtain ⟨k0,ke,ko⟩:=pull src.T.κ ok
  obtain ⟨v0,vo⟩:=ZF.exists_omega V
  have ve:j.map v0=src.v:=(src.real.1.eq_l W.1 (image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP W) vo)).symm
  obtain ⟨A,asp⟩:=ZF.fseq_space_exists_l I0 V vo c0
  obtain ⟨K0,ksp⟩:=ZF.fseq_space_exists_l I0 V vo k0
  obtain ⟨P,pow⟩:=ZF.exists_powerSet V K0
  have ωL:(hb_model_l Z q).IsOmega (j.map v0):=ve.symm ▸ src.real.1
  have ss:Fseq_space_d (kp_pair_l (ZF.modelsKP W)) src.v c (j.map A):=
    ve ▸ ce ▸ image_fseq_l V W j.map j.inj j.full vo ωL asp
  have od15 : ∀i:Fin 15,Ob_d p ([src.D,src.v,src.B,src.Ar,src.J,src.T.Q,src.T.H,
      c,src.T.len,src.Tfin,src.z,src.o,src.T.κ,j.map A,j.map P].get i).val:=by
    intro i
    have cases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14:=by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i
    · exact src.dO
    · exact src.vo
    · exact src.bo
    · exact src.aro
    · exact src.jo
    · exact src.qo
    · exact src.ho
    · exact strong_source_ordinal_od Z (q:=q) (p':=p) oc
    · exact src.lenO
    · exact src.to'
    · exact src.zo
    · exact src.oo
    · exact src.κO
    · exact oa_bracket_l.mp (ha_oa_l A.property)
    · exact oa_bracket_l.mp (ha_oa_l P.property)
  obtain ⟨F,fam,fn,dom,fo⟩:=local_vote_family_od Z real ord xr deg pair so do' ss od15
  obtain ⟨F0,eq,fn0,dom0⟩:=vote_family_hod_recover Z real ord xr deg pair so do' po A P fam fn dom fo
  exact ⟨⟨v0,c0,k0,A,K0,P,F0,vo,co,ko,ve,ce,ke,asp,ksp,pow,fn0,dom0,eq.symm ▸ fam⟩⟩

end
#print axioms actual_vote_family
end UltimateL.RouteCol.LCFD
