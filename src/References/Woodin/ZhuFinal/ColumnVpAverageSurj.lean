import ColumnVpODTracks
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpSurjectionSet / vpSurjectionSet_m (d a C) in M using Z,I,Z.1 :=
  ⟪∀f,f∈C↔Formula.satisfies_isFunctionFromTo_iff(f,d,a)∧Formula.satisfies_isSurjectiveOnto_iff(f,d,a)⟫

theorem vp_surjection_set_exists {d a : M.Domain} : ∃C,VpSurjectionSet Z d a C := by
  obtain ⟨V,vs⟩ := ZF.exists_functionSpace Z I d a
  obtainₛ C,cr := ⟪f∈V | Formula.satisfies_isSurjectiveOnto_iff(f,d,a)⟫ using I
  exact ⟨C,fun f=>(cr f).trans (and_congr (vs f) Iff.rfl)⟩

theorem vp_surjection_set_od {d a C p : M.Domain} (cs : VpSurjectionSet Z d a C)
    (do' : Ob_d p d) (ao : Ob_d p a) : Ob_d p C := by
  let φ : UnarySchema 2 := ⟨closedₛ vpSurjectionSet_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[d,a].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases do' (Fin.cases ao (fun i=>i.elim0)))
  intro V
  have read : φ.denote ρ V↔VpSurjectionSet Z d a V := by
    simp only [φ,schema_eval,vpSurjectionSet_sat_l Z]; rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members V C fun f=>(h f).trans (cs f).symm,fun eq=>eq.symm ▸ cs⟩

set_predicate VpAverageRead / vpAverageRead_m (S d C B o r t) in M using Z,I,Z.1 :=
  ⟪∃y∈d,∃u∈d,TwoTracks(B,r,y,u)∧∃q,kpair0_sat_l(q,S,y)∧
    ((∃f,VpLeastObIn(C,q,f)∧rd_entry0_sat_l(u,t,f))∨((∀f,¬VpLeastObIn(C,q,f))∧t=o))⟫

set_predicate VpAverageGraph / vpAverageGraph_m (S d a C B o F) in M using Z,I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,d,a)∧
    ∀r t,rd_entry0_sat_l(r,t,F)↔r∈d∧VpAverageRead(S,d,C,B,o,r,t)⟫

theorem vp_average_graph_od {S d a C B o F p : M.Domain} (fg : VpAverageGraph Z S d a C B o F)
    (so : Ob_d p S) (do' : Ob_d p d) (ao : Ob_d p a) (co : Ob_d p C) (bo : Ob_d p B) (oo : Ob_d p o) :
    Ob_d p F := by
  let φ : UnarySchema 6 := ⟨closedₛ vpAverageGraph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i=>[S,d,a,C,B,o].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases so (Fin.cases do' (Fin.cases ao (Fin.cases co (Fin.cases bo (Fin.cases oo (fun i=>i.elim0)))))))
  intro G
  have read : φ.denote ρ G↔VpAverageGraph Z S d a C B o G := by
    simp only [φ,schema_eval,vpAverageGraph_sat_l Z]; rfl
  exact read.trans ⟨fun h=>h.1.1.1.eq_of_pairMember_iff Z.1 fg.1.1.1 (fun r t=>(h.2 r t).trans (fg.2 r t).symm),
    fun eq=>eq.symm ▸ fg⟩

theorem vp_average_surjection {S w R x d a p : M.Domain}
    (real : Baire_d I w R) (ord : ∀z,M.mem z S→M.IsOrdinal z)
    (xr : M.mem x R) (deg : RelDegree R S x d) (oa : M.IsOrdinal a) (ne : ∃o,M.mem o a)
    (so : Ob_d p S) (do' : Ob_d p d)
    (hit : ∃q f,KPair_d M q S x∧M.IsSetFunctionFromTo I f d a∧M.IsSetSurjectiveOnto I f d a∧Ob_d q f) :
    ∃F,M.IsSetFunctionFromTo I F d a∧M.IsSetSurjectiveOnto I F d a∧Ob_d p F := by
  obtain ⟨o,oa'⟩ := ne
  obtain ⟨Q,B,L,H,base,bo⟩ := vp_ob_steering_base Z real ord so
  have closed := vp_degree_track_closed Z real base deg
  obtain ⟨C,cs⟩ := vp_surjection_set_exists Z (d:=d) (a:=a)
  obtainₛ (point) F,ff,fr := ⟪r∈d ↦ t∈a | VpAverageRead(S,d,C,B,o,r,t)⟫ using I
  case value =>
    intro r rd
    obtain ⟨y,u,yd,ud,tracks⟩ := closed.2 r rd
    obtain ⟨q,pair⟩ := I.total S y
    have uniqueRead {t t' : M.Domain} (one : VpAverageRead Z S d C B o r t)
        (two : VpAverageRead Z S d C B o r t') : t=t' := by
      obtain ⟨y1,y1d,u1,u1d,tr1,q1,p1,h1⟩ := one
      obtain ⟨y2,y2d,u2,u2d,tr2,q2,p2,h2⟩ := two
      have fn z (zd : M.mem z d) := (real.2 z).mp ((deg z).mp zd).1
      obtain ⟨rfl,rfl⟩ := two_tracks_split_unique Z base.code (fn r rd) (fn y1 y1d) (fn u1 u1d) (fn y2 y2d) (fn u2 u2d) tr1 tr2
      obtain rfl := kpair_unique_l M Z.1 p1 p2
      rcases h1 with ⟨f,fmin,ut⟩|⟨no,eq⟩
      · rcases h2 with ⟨g,gmin,ut'⟩|⟨no',_⟩
        · obtain rfl := vp_least_ob_in_unique Z fmin gmin
          exact ((cs f).mp fmin.1).1.1.2 u1 t t' ut ut'
        · exact (no' f fmin).elim
      · rcases h2 with ⟨g,gmin,_⟩|⟨_,eq'⟩
        · exact (no g gmin).elim
        · exact (Z.1.eq_of_same_members _ _ eq).trans (Z.1.eq_of_same_members _ _ eq').symm
    by_cases yes : ∃f,VpLeastObIn Z C q f
    · obtain ⟨f,fmin⟩ := yes
      obtain ⟨t,ta,ut⟩ := ((cs f).mp fmin.1).1.2.2 u ud
      have rd' : VpAverageRead Z S d C B o r t := ⟨y,yd,u,ud,tracks,q,pair,.inl ⟨f,fmin,ut⟩⟩
      exact ⟨t,ta,rd',fun t' h=>uniqueRead rd' h⟩
    · have rd' : VpAverageRead Z S d C B o r o := ⟨y,yd,u,ud,tracks,q,pair,.inr ⟨fun f hf=>yes ⟨f,hf⟩,fun _=>Iff.rfl⟩⟩
      exact ⟨o,oa',rd',fun t' h=>uniqueRead rd' h⟩
  obtain ⟨q,g,qp,gf,go,god⟩ := hit
  obtain ⟨f,fmin⟩ := vp_least_ob_in_exists Z ⟨g,(cs g).mpr ⟨gf,go⟩,god⟩
  have fo : M.IsSetSurjectiveOnto I F d a := by
    intro t ta
    obtain ⟨u,ud,ut⟩ := ((cs f).mp fmin.1).2 t ta
    have xd := (deg x).mpr ⟨xr,rel_le_refl Z S x⟩
    obtain ⟨r,rd,tracks⟩ := closed.1 x u xd ud
    exact ⟨r,rd,(fr r t).mpr ⟨rd,x,xd,u,ud,tracks,q,qp,.inl ⟨f,fmin,ut⟩⟩⟩
  have odF := vp_average_graph_od Z ⟨ff,fr⟩ so do' (ob_ordinal_l Z p oa)
    (vp_surjection_set_od Z cs do' (ob_ordinal_l Z p oa)) bo (ob_ordinal_l Z p (oa.mem oa'))
  exact ⟨F,ff,fo,odF⟩

#print axioms vp_average_surjection
end UltimateL.RouteCol

