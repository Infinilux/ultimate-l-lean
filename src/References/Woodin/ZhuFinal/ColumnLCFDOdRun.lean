import ColumnLCFDCanonicalTables
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem base_query_read (φ:UnarySchema 3) {D θ R X B:M.Domain}
    (spec:BaseTableSpec φ D θ R X B):
    ∀H c r,LCQuery (M:=M) B H c r↔M.mem H X∧M.mem c θ∧M.mem r R∧
      φ.denote (⟨fun i=>[H,c,D].get i,fun _=>D⟩:Env M 3) r:=by
  obtain ⟨G,gp⟩:=ZF.exists_cartesianProduct Z I θ R
  intro H c r
  constructor
  · rintro ⟨V,hv,cr⟩
    have h:=(spec.2 H V).mp hv
    exact ⟨h.1,(h.2.2 c r).mp cr⟩
  · rintro ⟨hx,ct,rr,test⟩
    obtain ⟨V,_,rows⟩:=base_rows_exists Z φ D H gp
    exact ⟨V,(spec.2 H V).mpr ⟨hx,rows⟩,(rows.2 c r).mpr ⟨ct,rr,test⟩⟩

include Z in
theorem conj_query_read {w R P J B θ X Q:M.Domain}
    (spec:LCConjTableSpec (M:=M) w R P J B θ X Q):
    ∀H c r,LCQuery (M:=M) Q H c r↔M.mem H X∧M.mem c θ∧M.mem r R∧LCAllTest (M:=M) w R P J B H c r:=by
  obtain ⟨G,gp⟩:=ZF.exists_cartesianProduct Z I θ R
  intro H c r
  constructor
  · rintro ⟨V,hv,cr⟩
    have h:=(spec.2 H V).mp hv
    exact ⟨h.1,(h.2.2 c r).mp cr⟩
  · rintro ⟨hx,ct,rr,test⟩
    obtain ⟨V,_,rows⟩:=conj_rows_exists Z (w:=w) (P:=P) (J:=J) (B:=B) (H:=H) gp
    exact ⟨V,(spec.2 H V).mpr ⟨hx,rows⟩,(rows.2 c r).mpr ⟨ct,rr,test⟩⟩

theorem local_stamped_run_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {θ B P Q:(hb_model_l Z q).Domain}
    (reg:(hb_model_l Z q).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ)
    (lim:∀a,(hb_model_l Z q).mem a θ→∃b,(hb_model_l Z q).mem b θ∧(hb_model_l Z q).mem a b)
    (space:LCRecordSpace (M:=hb_model_l Z q) θ B P)
    (od:∀i:Fin 4,Ob_d p ([Q,B,θ,P].get i).val):
    ∃F:(hb_model_l Z q).Domain,
      (hb_model_l Z q).IsRecursiveSequenceIn (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q)))
        (LCStampedStep (M:=hb_model_l Z q) Q B θ) F θ P∧Ob_d p F.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  have sp t:N.mem t P↔∃e c U,N.mem e θ∧N.mem c θ∧N.MemberSubset U B∧LCRecord (M:=N) t e c U:=
    (space t).trans ⟨fun ⟨e,et,c,ct,U,us,r⟩=>⟨e,c,U,et,ct,us,r⟩,fun ⟨e,c,U,et,ct,us,r⟩=>⟨e,et,c,ct,U,us,r⟩⟩
  obtain ⟨F,rec,unique⟩:=stamped_sequence C reg lim sp (Q:=Q)
  let pars:TermVector 3 5:=TermVector.ofFn (fun i=>[.bound 1,.bound 2,.bound 3].get i)
  let ψ:UnarySchema 4:=⟨closedₛ[by
    apply Formula.isRecursiveSequenceIn_freeClosed <;>
    first | rfl | exact lc_stamped_schema.code.closed |
      intro i; simp [pars]; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) i]
    Formula.isRecursiveSequenceIn kpair_convention_l lc_stamped_schema pars .newest (.bound 3) (.bound 4)⟩
  let ρ:Env N 4:=⟨fun i=>[Q,B,θ,P].get i,fun _=>Q⟩
  refine ⟨F,rec,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ od F
  intro G
  have sat:ψ.denote ρ G↔N.IsRecursiveSequenceIn J (LCStampedStep (M:=N) Q B θ) G θ P:=by
    simp only [ψ,ρ,schema_eval,Formula.satisfies_isRecursiveSequenceIn_iff J W.1]
    have eq:pars.evalEnv (ρ.push G)=(⟨fun i=>[Q,B,θ].get i,fun _=>Q⟩:Env N 3):=by
      apply congrArg (fun f:Fin 3→N.Domain=>(⟨f,fun _=>Q⟩:Env N 3))
      funext i
      refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) i
    rw [eq]
    constructor
    · intro h
      exact ⟨h.1,fun i ii t it=>by obtain ⟨H,hr,step⟩:=h.2 i ii t it;exact ⟨H,hr,(lc_stamped_read C ..).mp step⟩⟩
    · intro h
      exact ⟨h.1,fun i ii t it=>by obtain ⟨H,hr,step⟩:=h.2 i ii t it;exact ⟨H,hr,(lc_stamped_read C ..).mpr step⟩⟩
  exact sat.trans ⟨fun h=>unique _ h,fun eq=>eq.symm ▸ rec⟩

theorem local_history_restriction_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {F H a:(hb_model_l Z q).Domain}
    (fo:Ob_d p F.val) (ao:Ob_d p a.val)
    (hr:(hb_model_l Z q).IsRestrictionOf (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) H F a):
    Ob_d p H.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let ψ:UnarySchema 2:=⟨closedₛ vpGrowRestriction_m .newest (.bound 1) (.bound 2)⟩
  let ρ:Env N 2:=⟨fun i=>[F,a].get i,fun _=>F⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ (Fin.cases fo (Fin.cases ao (fun i=>i.elim0))) H
  intro H'
  have sat:ψ.denote ρ H'↔N.IsRestrictionOf (kp_pair_l (ZF.modelsKP W)) H' F a:=by
    simp only [ψ,ρ,schema_eval,vpGrowRestriction_sat_l W.1];rfl
  refine sat.trans ⟨fun h=>?_,fun eq=>eq.symm ▸ hr⟩
  apply W.1.eq_of_same_members
  intro t
  constructor
  · intro ht
    obtain ⟨i,v,pair⟩:=h.1 t ht
    obtain ⟨t',pair',th⟩:=(hr.2 i v).mpr ((h.2 i v).mp ⟨t,pair,ht⟩)
    exact kpair_unique_l N W.1 pair' pair ▸ th
  · intro ht
    obtain ⟨i,v,pair⟩:=hr.1 t ht
    obtain ⟨t',pair',th⟩:=(h.2 i v).mpr ((hr.2 i v).mp ⟨t,pair,ht⟩)
    exact kpair_unique_l N W.1 pair' pair ▸ th

#print axioms local_stamped_run_od
#print axioms local_history_restriction_od
end UltimateL.RouteCol.LCFD
