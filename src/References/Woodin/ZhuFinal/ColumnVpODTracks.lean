import ColumnVpHartogsRegular
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_od_constant_real {w R p : M.Domain} (real : Baire_d I w R) :
    ∃c,M.mem c R∧Ob_d p c := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨c,cf,cr⟩ := ZF.exists_constantFunction Z I (source:=w) ow
  have cR := (real.2 c).mpr cf
  obtain ⟨B,pow⟩ := ZF.exists_powerSet Z w
  let φ : UnarySchema 2 := ⟨closedₛ (.conj
    (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 1))
    (.forallE (.imp (.mem .newest (.bound 2)) (rd_entry0_m .newest (.bound 3) (.bound 1)))))⟩
  let ρ : Env M 2 := ⟨fun i=>[w,o].get i,fun _=>o⟩
  have read y : φ.denote ρ y↔ M.IsSetFunctionFromTo I y w w∧∀i,M.mem i w→Rd_entry_d i o y := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,Formula.satisfies_isFunctionFromTo_iff I Z.1]
    rfl
  refine ⟨c,cR,?_⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K))
    (Fin.cases (ob_ordinal_l Z p ((real.1.isOrdinal K).mem ow)) (fun i=>i.elim0)))
  intro y
  refine (read y).trans ⟨?_,?_⟩
  · rintro ⟨yf,yr⟩
    exact (fn0_of_function_l K yf).ext_l Z.1 (fn0_of_function_l K cf)
      (fun i iw=>⟨o,yr i iw,(cr i o).mpr ⟨iw,rfl⟩⟩)
  · rintro rfl
    exact ⟨cf,fun i iw=>(cr i o).mpr ⟨iw,rfl⟩⟩

theorem vp_ob_steering_base {w R S p : M.Domain} (real : Baire_d I w R)
    (ord : ∀a,M.mem a S→M.IsOrdinal a) (so : Ob_d p S) :
    ∃Q B L H,SteeringBase Z S w Q B L H∧Ob_d p B := by
  obtain ⟨Q,B,L,H,base⟩ := steering_base_exists Z (S:=S) real.1
  obtain ⟨c,cR,co⟩ := vp_od_constant_real Z (p:=p) real
  obtain ⟨U,seed⟩ := seed_exists Z S c
  obtain ⟨v,Q',B',L',H',vw,qq,bb,ll,hh,code,clock⟩ := base.localRead c U seed
  obtain ⟨q,qp⟩ := I.total S c
  have qo := ob_pair_l Z p so co qp
  have bq := relative_factor_all_ob Z real.1 ord (fn0_of_function_l K ((real.2 c).mp cR)) seed qp B (bb ▸ B'.property)
  exact ⟨Q,B,L,H,base,ob_trans_l Z qo bq⟩

theorem vp_degree_track_closed {w R S x d Q B L H : M.Domain}
    (real : Baire_d I w R) (base : SteeringBase Z S w Q B L H) (deg : RelDegree R S x d) :
    (∀a b,M.mem a d→M.mem b d→∃r,M.mem r d∧TwoTracks (M:=M) B r a b)∧
    (∀r,M.mem r d→∃a b,M.mem a d∧M.mem b d∧TwoTracks (M:=M) B r a b) := by
  obtain ⟨U,seed⟩ := seed_exists Z S x
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let i : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,d',vw,dd,real'⟩ := relative_degree_is_inner_reals Z real seed deg
  obtain ⟨v',Q',B',L',H',vw',qq,bb,ll,hh,code,clock⟩ := base.localRead x U seed
  obtain rfl : v'=v := Subtype.ext (vw'.trans vw.symm)
  constructor
  · intro a b ad bd
    obtain ⟨a',ad',rfl⟩ := (i.full d' a).mp (show M.mem a (i.map d') from by rw [show i.map d'=d from dd]; exact ad)
    obtain ⟨b',bd',rfl⟩ := (i.full d' b).mp (show M.mem b (i.map d') from by rw [show i.map d'=d from dd]; exact bd)
    obtain ⟨r,rf,tr⟩ := two_tracks_join W code ((real'.2 a').mp ad') ((real'.2 b').mp bd')
    have trM := two_tracks_image Z W i code rf ((real'.2 a').mp ad') ((real'.2 b').mp bd') tr
    exact ⟨r.val,dd ▸ i.mem.mpr ((real'.2 r).mpr rf),(show i.map B'=B from bb) ▸ trM⟩
  · intro r rd
    obtain ⟨r',rd',rfl⟩ := (i.full d' r).mp (show M.mem r (i.map d') from by rw [show i.map d'=d from dd]; exact rd)
    obtain ⟨a,b,af,bf,tr⟩ := two_tracks_split W code ((real'.2 r').mp rd')
    have trM := two_tracks_image Z W i code ((real'.2 r').mp rd') af bf tr
    exact ⟨a.val,b.val,dd ▸ i.mem.mpr ((real'.2 a).mpr af),dd ▸ i.mem.mpr ((real'.2 b).mpr bf),(show i.map B'=B from bb) ▸ trM⟩

#print axioms vp_ob_steering_base
#print axioms vp_degree_track_closed
end UltimateL.RouteCol

