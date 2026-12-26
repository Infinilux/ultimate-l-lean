import ColumnVpRankCanonicalBase
import ColumnVpHODRankInputs
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
set_option maxHeartbeats 1600000
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_hod_rank_base_od {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {b : VpHODRankInputs Z q} {B : (hb_model_l Z q).Domain}
    (bo : Ob_d p b.w.val∧Ob_d p b.R.val∧Ob_d p b.T.val∧Ob_d p b.Q.val∧
      Ob_d p b.G.val∧Ob_d p b.J.val∧Ob_d p b.H.val∧Ob_d p b.Pω.val)
    (base : VpRankBase (M:=hb_model_l Z q) b.w b.R b.T b.Q b.G b.J b.H b.Pω B) :
    Ob_d p B.val := by
  let N := hb_model_l Z q
  let C := hb_model_zfc_l Z q
  let W := hb_model_zf_l Z q
  let φ : UnarySchema 8 := ⟨closedₛ vpRankBase_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let ρ : Env N 8 := ⟨fun i=>[b.w,b.R,b.T,b.Q,b.G,b.J,b.H,b.Pω].get i,fun _=>b.w⟩
  obtain ⟨wo,ro,to,qo,go,jo,ho,po'⟩ := bo
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ
    (Fin.cases wo (Fin.cases ro (Fin.cases to (Fin.cases qo (Fin.cases go (Fin.cases jo (Fin.cases ho (Fin.cases po' (fun i=>i.elim0))))))))) B
  intro B'
  have read : φ.denote ρ B' ↔ VpRankBase (M:=N) b.w b.R b.T b.Q b.G b.J b.H b.Pω B' := by
    simp only [φ,ρ,schema_eval,vpRankBase_sat_l]; rfl
  exact read.trans ⟨fun h=>vp_rank_base_unique C h base,fun e=>e.symm ▸ base⟩

theorem vp_hod_rank_payload_od {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {A U θ P : (hb_model_l Z q).Domain}
    (ao : Ob_d p A.val) (uo : Ob_d p U.val) (θo : Ob_d p θ.val)
    (table : VpPayloadTable (M:=hb_model_l Z q) A U θ P) :
    Ob_d p P.val := by
  let C := hb_model_zfc_l Z q
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let φ : UnarySchema 3 := ⟨closedₛ vpPayloadTable_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env N 3 := ⟨fun i=>[A,U,θ].get i,fun _=>A⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ
    (Fin.cases ao (Fin.cases uo (Fin.cases θo (fun i=>i.elim0)))) P
  intro Q
  have read : φ.denote ρ Q ↔ VpPayloadTable (M:=N) A U θ Q := by
    simp only [φ,ρ,schema_eval,vpPayloadTable_sat_l W.1]; rfl
  exact read.trans ⟨fun h=>vp_payload_table_unique C h table,fun e=>e.symm ▸ table⟩

#print axioms vp_hod_rank_base_od
#print axioms vp_hod_rank_payload_od
end UltimateL.RouteCol
