import YesMetaZFC.Model.Forcing.CCC.Predense
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! Actual countable positive-decision codes for all subsets of ω in a
ccc extension. Evaluation uses the actual interpreted generic set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonNicePositive / ghLarsonNicePositive_m (P R z b t i p) in M using Z.1 :=
  ⟪p ∈ P ∧ ¬ p = z ∧ ∃ s, check_sat_l(b,i,s) ∧ mem_force_sat_l(P,R,z,p,s,t)⟫

private set_predicate GhLarsonNiceRow / ghLarsonNiceRow_m (w P R z b t i D) in M using J, Z.1 :=
  ⟪(∀ p ∈ D, GhLarsonNicePositive(P,R,z,b,t,i,p)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(D,w) ∧
    ∀ p ∈ P, (∃ q, GhLarsonNicePositive(P,R,z,b,t,i,q) ∧ Cmp_d(P,R,z,p,q)) →
      ∃ q ∈ D, Cmp_d(P,R,z,p,q)⟫

include Z in
private theorem larson_nice_row_exists (C : M.Models ZFC) {w P R z b t i : M.Domain}
    (O : Cond_order_d M P R z) (ccc : Ccc_d M J w P R z) :
    ∃ D, GhLarsonNiceRow Z w P R z b t i D := by
  obtainₛ A,aa := ⟪p ∈ P | GhLarsonNicePositive(P,R,z,b,t,i,p)⟫
  have ap p : M.mem p A ↔ GhLarsonNicePositive (M:=M) P R z b t i p :=
    (aa p).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  obtain ⟨D,da,dc,dense⟩ := ccc_predense_l O C ccc (A:=A) (fun p pA => ⟨((ap p).mp pA).1,fun eq => ((ap p).mp pA).2.1 (eq ▸ fun _ => Iff.rfl)⟩)
  refine ⟨D,⟨fun p pD => (ap p).mp (da p pD),dc,?_⟩⟩
  intro p pp h
  exact dense p pp (h.imp fun q hq => ⟨(ap q).mpr hq.1,hq.2⟩)

include Z in
private theorem larson_nice_rows (C : M.Models ZFC) {w P R z b t : M.Domain}
    (O : Cond_order_d M P R z) (ccc : Ccc_d M J w P R z) :
    ∃ A F, M.IsSetFunctionFromTo J F w A ∧
      ∀ i D, Rd_entry_d i D F → GhLarsonNiceRow Z w P R z b t i D := by
  obtainₛ A,aa := ⟪𝒫(P)⟫
  obtainₛ U,uu := ⟪w ∪ A⟫
  obtainₛ T,_rT,tt := ⟪i,D ∈ U | i ∈ w ∧ D ∈ A ∧ GhLarsonNiceRow(w,P,R,z,b,t,i,D)⟫ using J
  have total i (iw : M.mem i w) : ∃ D, M.mem D A ∧ Rd_entry_d i D T := by
    obtain ⟨D,dr⟩ := larson_nice_row_exists Z C (b:=b) (t:=t) (i:=i) O ccc
    have dA := (aa D).mpr (fun p pD => (dr.1 p pD).1)
    exact ⟨D,dA,(tt i D).mpr ⟨(uu i).mpr (.inl iw),(uu D).mpr (.inr dA),iw,dA,dr⟩⟩
  obtain ⟨F,ff,read⟩ := ZFC.uniformize_l J C total
  exact ⟨A,F,ff,fun i D id => ((tt i D).mp (read i D id)).2.2.2.2⟩

private set_predicate GhLarsonCodeAt / ghLarsonCodeAt_m (i u) in M :=
  ⟪∃ p, kpair0_sat_l(u,i,p)⟫

include Z in
private theorem larson_nice_countable_graph (C : M.Models ZFC) {w P R z b t W : M.Domain}
    (O : Cond_order_d M P R z) (ccc : Ccc_d M J w P R z) (hw : M.IsOmega w)
    (prod : M.IsCartesianProduct J W w P) :
    ∃ A, M.MemberSubset A W ∧ M.CardinalLessOrEqual J A w ∧
      ∃ F FSpace, M.IsSetFunctionFromTo J F w FSpace ∧
        (∀ i D, Rd_entry_d i D F → GhLarsonNiceRow Z w P R z b t i D) ∧
        ∀ i p, Rd_entry_d i p A ↔ M.mem i w ∧ ∃ D, Rd_entry_d i D F ∧ M.mem p D := by
  obtain ⟨FSpace,F,ff,rows⟩ := larson_nice_rows Z C (b:=b) (t:=t) O ccc
  obtainₛ A,aa := ⟪u ∈ W | ∃ i ∈ w, ∃ p ∈ P, ∃ D,
    kpair0_sat_l(u,i,p) ∧ rd_entry0_sat_l(i,D,F) ∧ p ∈ D⟫
  have entry i p : Rd_entry_d i p A ↔ M.mem i w ∧ ∃ D, Rd_entry_d i D F ∧ M.mem p D := by
    constructor
    · rintro ⟨u,tag,ua⟩
      obtain ⟨_,j,jw,q,_,D,tag',jD,qD⟩ := (aa u).mp ua
      obtain ⟨rfl,rfl⟩ := J.injective tag tag'
      exact ⟨jw,D,jD,qD⟩
    · rintro ⟨iw,D,iD,pD⟩
      have pp := ((rows i D iD).1 p pD).1
      obtain ⟨u,tag⟩ := J.total i p
      exact ⟨u,tag,(aa u).mpr ⟨(prod u).mpr ⟨i,iw,p,pp,tag⟩,i,iw,p,pp,D,tag,iD,pD⟩⟩
  refine ⟨A,fun u uA => ((aa u).mp uA).1,?_,F,FSpace,ff,rows,entry⟩
  let φ : BinarySchema 0 := {code := closedₛ ghLarsonCodeAt_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => W⟩
  have sat i u : φ.denote ρ i u ↔ GhLarsonCodeAt (M:=M) i u := by
    simp only [φ,schema_eval]
    exact ghLarsonCodeAt_sat_l Z.1 ((ρ.push i).push u) (.bound 1) .newest
  let wle : M.CardinalLessOrEqual J w w :=
    ZF.exists_inclusionInjection Z J (fun _ h => h)
  apply ZFC.countable_cover_l J C hw φ ρ wle
  · intro i iw X xx
    obtain ⟨D,_,iD⟩ := ff.2.2 i iw
    obtainₛ (point) f,fi,read := ⟪u ∈ X ↦ p ∈ D | kpair0_sat_l(u,i,p)⟫ using J
    case value =>
      intro u uX
      obtain ⟨uA,ph⟩ := (xx u).mp uX
      obtain ⟨p,tag⟩ := (sat i u).mp ph
      obtain ⟨_,E,iE,pE⟩ := (entry i p).mp ⟨u,tag,uA⟩
      have eq := ff.1.2 i E D iE iD
      exact ⟨p,eq ▸ pE,tag,fun q tq => (J.injective tag tq).2⟩
    have inj : M.IsSetInjectionFromTo J f X D := ⟨fi,fun u v p up vp =>
      J.unique ((read u p).mp up).2 ((read v p).mp vp).2⟩
    obtain ⟨g,gg⟩ := (rows i D iD).2.1
    exact ZF.exists_compositionInjection Z J inj gg
  · intro u uA
    obtain ⟨_,i,iw,p,_,D,tag,_,_⟩ := (aa u).mp uA
    exact ⟨i,iw,(sat i u).mpr ⟨p,tag⟩⟩

include Z in
theorem gh_larson_nice_code_of_value (C : M.Models ZFC) {w P R z b t W : M.Domain}
    (O : Cond_order_d M P R z) (ccc : Ccc_d M J w P R z) (hw : M.IsOmega w)
    (prod : M.IsCartesianProduct J W w P)
    {G : M.Domain → Prop} (g : Generic_d M P R z G) (bg : G b)
    (e : M.Domain → (extension_l M Z P R z G).Domain)
    (ev : ∀ i s, Check_d M b i s → Qval_d M P R z G s (e i))
    {x : (extension_l M Z P R z G).Domain}
    (tx : Qval_d M P R z G t x) :
    ∃ A, M.MemberSubset A W ∧ M.CardinalLessOrEqual J A w ∧
      ∀ i, M.mem i w → ((extension_l M Z P R z G).mem (e i) x ↔
        ∃ p, G p ∧ Rd_entry_d i p A) := by
  obtain ⟨A,sub,count,F,FSpace,ff,rows,entry⟩ := larson_nice_countable_graph Z C
    (b:=b) (t:=t) O ccc hw prod
  refine ⟨A,sub,count,fun i iw => ?_⟩
  let E := extension_l M Z P R z G
  obtain ⟨D,_,iD⟩ := ff.2.2 i iw
  have dr := rows i D iD
  constructor
  · intro ix
    obtain ⟨s,si,_,_⟩ := zf_check_l M Z (g.proper b bg).1 i
    obtain ⟨p,pg,pt⟩ := (qval_mem_forcing_l O Z g (ev i s si) tx).mpr ix
    have pp := g.proper p pg
    have pos : GhLarsonNicePositive (M:=M) P R z b t i p :=
      ⟨pp.1,fun eq => pp.2 (Z.1.eq_of_same_members p z eq),s,si,pt⟩
    obtainₛ U,uu := ⟪r ∈ P | ∃ q ∈ D, rd_entry0_sat_l(r,q,R)⟫
    have dense : Dense_d M P R z (fun q => M.mem q U) p := by
      intro q qp
      obtain ⟨a,aD,r,rq,ra⟩ := dr.2.2 q qp.1
        ⟨p,pos,q,below_refl_l O qp.1 qp.2.1,qp.2.2⟩
      exact ⟨r,rq,(uu r).mpr ⟨rq.1,a,aD,ra⟩⟩
    obtain ⟨r,rg,rU⟩ := g.meets p pg U dense
    obtain ⟨_,q,qD,rq⟩ := (uu r).mp rU
    have qg := g.upward r q rg (dr.1 q qD).1 rq
    exact ⟨q,qg,(entry i q).mpr ⟨iw,D,iD,qD⟩⟩
  · rintro ⟨p,pg,ip⟩
    obtain ⟨_,D',iD',pD⟩ := (entry i p).mp ip
    obtain ⟨_,_,s,si,pt⟩ := (rows i D' iD').1 p pD
    exact (qval_mem_forcing_l O Z g (ev i s si) tx).mp ⟨p,pg,pt⟩

#print axioms gh_larson_nice_code_of_value

end UltimateL.Intro.RankMarker
