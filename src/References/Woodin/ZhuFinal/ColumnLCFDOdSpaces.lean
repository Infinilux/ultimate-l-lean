import ColumnLCFDPositiveQuery
import ColumnVpHODUniqueOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCRecordSpace / lcRecordSpace_m (θ R P) in M :=
  ⟪∀t,t∈P↔∃e∈θ,∃c∈θ,∃U,U⊆R∧LCRecord(t,e,c,U)⟫
set_predicate LCHistorySpace / lcHistorySpace_m (θ P X) in M using Z,I,Z.1 :=
  ⟪∀H,H∈X↔LCHistory(θ,P,H)⟫

theorem local_records_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {θ B:(hb_model_l Z q).Domain}
    (θo:Ob_d p θ.val) (bo:Ob_d p B.val):
    ∃P:(hb_model_l Z q).Domain,
      LCRecordSpace (M:=hb_model_l Z q) θ B P∧Ob_d p P.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨P,read⟩:=record_space C θ B
  have spec:LCRecordSpace (M:=N) θ B P:=fun t=>(read t).trans
    ⟨fun ⟨e,c,U,et,ct,us,h⟩=>⟨e,et,c,ct,U,us,h⟩,
      fun ⟨e,et,c,ct,U,us,h⟩=>⟨e,c,U,et,ct,us,h⟩⟩
  let φ:UnarySchema 2:=⟨closedₛ lcRecordSpace_m (.bound 1) (.bound 2) .newest⟩
  let ρ:Env N 2:=⟨fun i=>[θ,B].get i,fun _=>θ⟩
  refine ⟨P,spec,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ (Fin.cases θo (Fin.cases bo (fun i=>i.elim0))) P
  intro P'
  have sat:φ.denote ρ P'↔LCRecordSpace (M:=N) θ B P':=by
    simp only [φ,ρ,schema_eval,lcRecordSpace_sat_l W.1];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun t=>(h t).trans (spec t).symm,
    fun eq=>eq.symm ▸ spec⟩

theorem local_histories_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {θ P:(hb_model_l Z q).Domain} (oθ:(hb_model_l Z q).IsOrdinal θ)
    (θo:Ob_d p θ.val) (po:Ob_d p P.val):
    ∃X:(hb_model_l Z q).Domain,LCHistorySpace (M:=hb_model_l Z q) θ P X∧Ob_d p X.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨X,read⟩:=history_space W θ P oθ
  have spec:LCHistorySpace (M:=N) θ P X:=fun h=>(read h).trans (exists_congr fun i=>
    and_congr Iff.rfl ⟨fn0_of_function_l (ZF.modelsKP W),fn0_function_l (ZF.modelsKP W)⟩)
  let φ:UnarySchema 2:=⟨closedₛ lcHistorySpace_m (.bound 1) (.bound 2) .newest⟩
  let ρ:Env N 2:=⟨fun i=>[θ,P].get i,fun _=>θ⟩
  refine ⟨X,spec,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ (Fin.cases θo (Fin.cases po (fun i=>i.elim0))) X
  intro X'
  have sat:φ.denote ρ X'↔LCHistorySpace (M:=N) θ P X':=by
    simp only [φ,ρ,schema_eval,lcHistorySpace_sat_l W];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun t=>(h t).trans (spec t).symm,
    fun eq=>eq.symm ▸ spec⟩

#print axioms local_records_od
#print axioms local_histories_od
end UltimateL.RouteCol.LCFD
