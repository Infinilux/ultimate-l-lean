import ColumnVpRankActualModel
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure VpHODRankInputs (q : M.Domain) where
  w : (hb_model_l Z q).Domain
  R : (hb_model_l Z q).Domain
  θ : (hb_model_l Z q).Domain
  A : (hb_model_l Z q).Domain
  T : (hb_model_l Z q).Domain
  Q : (hb_model_l Z q).Domain
  G : (hb_model_l Z q).Domain
  J : (hb_model_l Z q).Domain
  H : (hb_model_l Z q).Domain
  Pω : (hb_model_l Z q).Domain

def VpHODRankInputs.Valid {q : M.Domain} (b : VpHODRankInputs Z q) : Prop :=
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let I' := kp_pair_l (ZF.modelsKP W)
  Baire_d I' b.w b.R∧N.IsHartogsNumber I' b.θ b.R∧
  N.IsSetFunction I' b.A∧N.IsDomainOf I' b.θ b.A∧
  (∀a f,Rd_entry_d a f b.A→∀p,N.mem p f→∃y c,N.mem y b.R∧N.mem c a∧KPair_d N p y c)∧
  Fseq_space_d I' b.w b.w b.T∧
  N.IsCartesianProduct I' b.Q b.w b.w∧N.IsSetInjectionFromTo I' b.J b.Q b.w∧
  N.IsCartesianProduct I' b.G b.T b.T∧N.IsSetInjectionFromTo I' b.H b.G b.w∧N.IsPowerSetOf b.Pω b.w

include Z in
theorem vp_hod_rank_inputs {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (ord : ∀a,M.mem a S→M.IsOrdinal a) (xr : M.mem x R)
    (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (cap : ∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so : Ob_d p S) (do' : Ob_d p d) (po : Ob_d q p) :
    ∃b : VpHODRankInputs Z q,b.Valid Z∧b.w.val=w∧b.R.val=d∧
      Ob_d p b.w.val∧Ob_d p b.R.val∧Ob_d p b.θ.val∧Ob_d p b.A.val∧
      Ob_d p b.T.val∧Ob_d p b.Q.val∧Ob_d p b.G.val∧Ob_d p b.J.val∧Ob_d p b.H.val∧Ob_d p b.Pω.val∧
      (∃f,M.IsSetFunctionFromTo I f w b.θ.val∧M.IsSetSurjectiveOnto I f w b.θ.val) := by
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,B,θ,vw,bd,br,_,th,_,counted,hit,_⟩ := vp_hod_od_theta Z real ad dc ord xr deg pair cap so do' po
  have bOD : Ob_d p B.val := bd.symm ▸ do'
  have θOD : Ob_d p θ.val := ob_ordinal_l Z p ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp th.1)
  have vOD : Ob_d p v.val := ob_ordinal_l Z p ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp (br.1.isOrdinal (ZF.modelsKP W)))
  obtain ⟨A,ao,af,ad',rows,_⟩ := vp_norm_table_local Z po bOD th.1 (bd.symm ▸ hit)
  obtain ⟨b,bv,_,to,_,_,_,_⟩ := vp_hod_arithmetic_basis (p:=p) Z br
  have eq : b.w=v := bv.reals.1.eq_l W.1 br.1
  have space : Fseq_space_d J v v b.T := eq ▸ bv.finite
  obtain ⟨Q,J',qp,qi,qo,jo⟩ := vp_hod_omega_index (p:=p) Z br.1
  obtain ⟨G,H,gp,hi,go,ho⟩ := vp_hod_pair_index (p:=p) Z br.1 space
  obtain ⟨Pω,ps⟩ := ZF.exists_powerSet W v
  let φ : UnarySchema 1 := ⟨closedₛ Formula.isPowerSet .newest (.bound 1)⟩
  let ρ : Env N 1 := ⟨fun _=>v,fun _=>v⟩
  have po' : Ob_d p Pω.val := vp_hod_unique_od Z real ord xr deg pair so do' φ ρ (fun _=>vOD) Pω (by
    intro P
    have read : φ.denote ρ P ↔ N.IsPowerSetOf P v := by
      simp only [φ,schema_eval,Formula.satisfies_isPowerSet_iff,ρ]; rfl
    exact read.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun a=>(h a).trans (ps a).symm,fun e=>e.symm ▸ ps⟩)
  exact ⟨⟨v,B,θ,A,b.T,Q,G,J',H,Pω⟩,⟨br,th,af,ad',rows,space,qp,qi,gp,hi,ps⟩,vw,bd,
    vOD,bOD,θOD,ao,to,qo,go,jo,ho,po',counted⟩
#print axioms vp_hod_rank_inputs
end UltimateL.RouteCol
