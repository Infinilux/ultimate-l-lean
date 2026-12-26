import ColumnLCFDOdSpaces
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def BaseTableSpec (φ:UnarySchema 3) (D θ R X B:M.Domain):Prop:=
  LCRelShape (M:=M) B∧∀H V,Rd_entry_d H V B↔M.mem H X∧BaseRows φ D θ R H V

set_predicate LCMember / lcMember_m (a X) in M := ⟪a∈X⟫
noncomputable def base_spec_m (φ:UnarySchema 3) {n} (D θ R X B:Term n):Formula 1 n :=
  .conj (lcRelShape_m B) (.forallE (.forallE (.iff
    (rd_entry0_m (.bound 1) .newest B.weaken.weaken)
    (.conj (lcMember_m (.bound 1) X.weaken.weaken)
      (base_rows_m φ D.weaken.weaken θ.weaken.weaken R.weaken.weaken (.bound 1) .newest)))))

theorem base_spec_closed (φ:UnarySchema 3) {n} (D θ R X B:Term n)
    (d:D.freeSupport=[]) (t:θ.freeSupport=[]) (r:R.freeSupport=[]) (x:X.freeSupport=[]) (b:B.freeSupport=[]):
    (base_spec_m φ D θ R X B).FreeClosed:=by
  simp only [base_spec_m,Definitional.Formula.FreeClosed]
  exact ⟨lcRelShape_m_freeClosed _ b,⟨rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using b),
    ⟨lcMember_m_freeClosed _ _ rfl (by simpa using x),
      base_rows_closed _ _ _ _ _ _ (by simpa using d) (by simpa using t) (by simpa using r) rfl rfl⟩⟩⟩

include Z in
theorem base_spec_read (φ:UnarySchema 3) {n} (ρ:Env M n) (D θ R X B:Term n):
    Formula.satisfies ρ (base_spec_m φ D θ R X B)↔
    BaseTableSpec φ (D.eval ρ) (θ.eval ρ) (R.eval ρ) (X.eval ρ) (B.eval ρ):=by
  simp only [base_spec_m,BaseTableSpec,Formula.satisfies_conj_iff,lcRelShape_sat_l Z.1,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1,
    lcMember_sat_l,base_rows_read Z,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

include Z in
theorem base_spec_exists (φ:UnarySchema 3) (D θ R X:M.Domain):
    ∃B,BaseTableSpec φ D θ R X B:=by
  obtainₛ G,gp:=⟪θ × R⟫ using I
  obtainₛ V,vp:=⟪𝒫(G)⟫
  let ψ:BinarySchema 3:=⟨closedₛ[base_rows_closed φ _ _ _ _ _ rfl rfl rfl rfl rfl]
    base_rows_m φ (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[D,θ,R].get i,fun _=>D⟩
  have sat H U:ψ.denote ρ H U↔BaseRows φ D θ R H U:=by
    simp only [ψ,ρ,schema_eval,base_rows_read Z];rfl
  obtain ⟨B,bf,br⟩:=ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ
    (source:=X) (target:=V)
    (fun H _=>by obtain ⟨U,_,rows⟩:=base_rows_exists Z φ D H gp;exact ⟨U,(sat ..).mpr rows⟩)
    (fun H _ U U' h h'=>base_rows_unique Z ((sat ..).mp h) ((sat ..).mp h'))
    (fun H U _ h=>(vp U).mpr (fun p pu=>by
      obtain ⟨c,r,pair⟩:=((sat ..).mp h).1 p pu
      obtain ⟨ct,rr,_⟩:=((sat ..).mp h).2 c r |>.mp ⟨p,pair,pu⟩
      exact (gp p).mpr ⟨c,ct,r,rr,pair⟩))
  exact ⟨B,bf.1.1,fun H U=>(br H U).trans (and_congr Iff.rfl (sat ..))⟩

set_predicate LCConjTableSpec / lcConjTableSpec_m (w R P J B θ X Q) in M :=
  ⟪LCRelShape(Q)∧∀H V,rd_entry0_sat_l(H,V,Q)↔H∈X∧LCConjRows(w,R,P,J,B,θ,H,V)⟫

include Z in
theorem conj_spec_exists (w R P J B θ X:M.Domain):
    ∃Q,LCConjTableSpec (M:=M) w R P J B θ X Q:=by
  obtainₛ G,gp:=⟪θ × R⟫ using I
  obtainₛ V,vp:=⟪𝒫(G)⟫
  obtainₛ (point) Q,qf,qr:=⟪H∈X ↦ U∈V | LCConjRows(w,R,P,J,B,θ,H,U)⟫ using I
  case value =>
    intro H hx
    obtain ⟨U,sub,rows⟩:=conj_rows_exists Z (w:=w) (P:=P) (J:=J) (B:=B) (H:=H) gp
    exact ⟨U,(vp U).mpr sub,rows,fun U' h=>conj_rows_unique Z rows h⟩
  exact ⟨Q,qf.1.1,qr⟩

include Z in
theorem base_spec_unique {φ:UnarySchema 3} {D θ R X B B':M.Domain}
    (l:BaseTableSpec φ D θ R X B) (r:BaseTableSpec φ D θ R X B'):B=B':=by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro h
    obtain ⟨H,V,pair⟩:=l.1 p h
    obtain ⟨p',pair',hp⟩:=(r.2 H V).mpr ((l.2 H V).mp ⟨p,pair,h⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ hp
  · intro h
    obtain ⟨H,V,pair⟩:=r.1 p h
    obtain ⟨p',pair',hp⟩:=(l.2 H V).mpr ((r.2 H V).mp ⟨p,pair,h⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ hp
include Z in
theorem conj_spec_unique {w R P J B θ X Q Q':M.Domain}
    (l:LCConjTableSpec (M:=M) w R P J B θ X Q)
    (r:LCConjTableSpec (M:=M) w R P J B θ X Q'):Q=Q':=by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro h
    obtain ⟨H,V,pair⟩:=l.1 p h
    obtain ⟨p',pair',hp⟩:=(r.2 H V).mpr ((l.2 H V).mp ⟨p,pair,h⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ hp
  · intro h
    obtain ⟨H,V,pair⟩:=r.1 p h
    obtain ⟨p',pair',hp⟩:=(l.2 H V).mpr ((r.2 H V).mp ⟨p,pair,h⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ hp

theorem local_base_table_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (φ:UnarySchema 3) {D θ B X:(hb_model_l Z q).Domain}
    (od:∀i:Fin 4,Ob_d p ([D,θ,B,X].get i).val):
    ∃A:(hb_model_l Z q).Domain,BaseTableSpec φ D θ B X A∧Ob_d p A.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨A,spec⟩:=base_spec_exists W φ D θ B X
  let ψ:UnarySchema 4:=⟨closedₛ[base_spec_closed φ _ _ _ _ _ rfl rfl rfl rfl rfl]
    base_spec_m φ (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ:Env N 4:=⟨fun i=>[D,θ,B,X].get i,fun _=>D⟩
  refine ⟨A,spec,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ od A
  intro A'
  have sat:ψ.denote ρ A'↔BaseTableSpec φ D θ B X A':=by
    simp only [ψ,ρ,schema_eval,base_spec_read W];rfl
  exact sat.trans ⟨fun h=>base_spec_unique W h spec,fun eq=>eq.symm ▸ spec⟩

theorem local_conjunction_table_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B P J C' θ X:(hb_model_l Z q).Domain}
    (od:∀i:Fin 7,Ob_d p ([v,B,P,J,C',θ,X].get i).val):
    ∃Q:(hb_model_l Z q).Domain,LCConjTableSpec (M:=hb_model_l Z q) v B P J C' θ X Q∧Ob_d p Q.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨Q,spec⟩:=conj_spec_exists W v B P J C' θ X
  let ψ:UnarySchema 7:=⟨closedₛ lcConjTableSpec_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let ρ:Env N 7:=⟨fun i=>[v,B,P,J,C',θ,X].get i,fun _=>v⟩
  refine ⟨Q,spec,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ od Q
  intro Q'
  have sat:ψ.denote ρ Q'↔LCConjTableSpec (M:=N) v B P J C' θ X Q':=by
    simp only [ψ,ρ,schema_eval,lcConjTableSpec_sat_l W.1];rfl
  exact sat.trans ⟨fun h=>conj_spec_unique W h spec,fun eq=>eq.symm ▸ spec⟩

#print axioms local_base_table_od
#print axioms local_conjunction_table_od
end UltimateL.RouteCol.LCFD
