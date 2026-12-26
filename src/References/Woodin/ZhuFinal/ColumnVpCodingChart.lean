import ColumnVpHODArithmeticBasis
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpResponseChart / vpResponseChart_m (w R T B V E d P) in M using Z,Z.1,I :=
  ⟪(∀t∈P,∃q y,kpair0_sat_l(t,q,y))∧∀q y,rd_entry0_sat_l(q,y,P)↔y∈R∧
    ∃c∈R,∃x∈R,kpair0_sat_l(q,c,x)∧Decodes(w,T,B,V,E,d,c,x,y,x)⟫

theorem vp_response_chart_exists {R : M.Domain} {b : Basis M} (bv : b.Valid Z R) :
    ∃P,VpResponseChart b.w R b.T b.U b.V b.E b.d P∧GhResponses (M:=M) b.w R P := by
  let w := b.w
  let T := b.T
  let B := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ X,prod := ⟪R × R⟫ using I
  obtainₛ U,rw := ⟪X ∪ R⟫
  obtainₛ P,pr,read := ⟪q,y ∈ U | y∈R∧∃ c ∈ R, ∃ x ∈ R,
    kpair0_sat_l(q,c,x) ∧ Decodes(w,T,B,V,E,d,c,x,y,x)⟫ using I
  have chart : VpResponseChart w R T B V E d P := by
    refine ⟨?_,?_⟩
    · intro t tp
      exact pr.1 t tp
    · intro q y
      constructor
      · intro h
        exact ((read q y).mp h).2.2
      · rintro ⟨yr,c,cr,x,xr,pair,hit⟩
        exact (read q y).mpr ⟨(rw q).mpr (.inl ((prod q).mpr ⟨c,cr,x,xr,pair⟩)),
          (rw y).mpr (.inr yr),yr,c,cr,x,xr,pair,hit⟩
  refine ⟨P,chart,fun f mf=>?_⟩
  have cf := (gh_continuous_iff_prefix_map Z bv.reals bv.finite).mpr mf
  obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z bv cf
  refine ⟨c,cr,fun x y xr yr=>?_⟩
  constructor
  · rintro ⟨q,cx,qy⟩
    obtain ⟨_,c',cr',x',xr',pair,hit⟩ := (chart.2 q y).mp qy
    obtain ⟨rfl,rfl⟩ := I.injective cx pair
    exact (code _ xr y yr _ xr).mp hit
  · intro xy
    obtain ⟨q,cx⟩ := I.total c x
    exact ⟨q,cx,(chart.2 q y).mpr ⟨yr,c,cr,x,xr,cx,(code x xr y yr x xr).mpr xy⟩⟩

include Z in
theorem vp_response_chart_unique {w R T B V E d P P' : M.Domain}
    (a : VpResponseChart w R T B V E d P) (b : VpResponseChart w R T B V E d P') : P=P' := by
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro tp
    obtain ⟨q,y,pair⟩ := a.1 t tp
    obtain ⟨s,sp,sP⟩ := (b.2 q y).mpr ((a.2 q y).mp ⟨t,pair,tp⟩)
    exact kpair_unique_l M Z.1 sp pair ▸ sP
  · intro tp
    obtain ⟨q,y,pair⟩ := b.1 t tp
    obtain ⟨s,sp,sP⟩ := (a.2 q y).mpr ((b.2 q y).mp ⟨t,pair,tp⟩)
    exact kpair_unique_l M Z.1 sp pair ▸ sP

set_predicate VpProgramEdge / vpProgramEdge_m (w R θ F P a b t u D E) in M using Z,Z.1,I :=
  ⟪(∀s∈D,∃p y,kpair0_sat_l(s,p,y))∧(∀s∈E,∃p y,kpair0_sat_l(s,p,y))∧
    (∀p y,rd_entry0_sat_l(p,y,D)↔p∈R∧y∈R∧GhEmit(w,R,a,p,y))∧
    ∀p y,rd_entry0_sat_l(p,y,E)↔p∈R∧y∈R∧GhGo(w,R,θ,F,P,a,b,t,u,p,y)⟫
set_predicate VpReachChart / vpReachChart_m (R D E U) in M :=
  ⟪(∀s∈U,∃p y,kpair0_sat_l(s,p,y))∧
    ∀p y,rd_entry0_sat_l(p,y,U)↔p∈R∧y∈R∧GhAccepts(R,D,E,p,y)⟫
set_predicate VpProgramChart / vpProgramChart_m (w R θ F P a b t u U) in M using Z,Z.1,I :=
  ⟪∃D E,VpProgramEdge(w,R,θ,F,P,a,b,t,u,D,E)∧VpReachChart(R,D,E,U)⟫

include Z in
theorem vp_reach_chart_exists (R D E : M.Domain) :
    ∃U,VpReachChart (M:=M) R D E U∧GhProgramRows (M:=M) R D E U := by
  obtainₛ U,ur,read := ⟪p,y ∈ R | GhAccepts(R,D,E,p,y)⟫ using I
  have introRow p y (pr : M.mem p R) (yr : M.mem y R)
      (h : Rd_entry_d p y D ∨ ∃ q, M.mem q R ∧ Rd_entry_d p q E ∧ Rd_entry_d q y U) :
      Rd_entry_d p y U := by
    refine (read p y).mpr ⟨pr,yr,fun X base prev => ?_⟩
    rcases h with py|⟨q,qr,pq,qy⟩
    · exact base p pr py
    · exact prev p pr q qr pq (((read q y).mp qy).2.2 X base prev)
  refine ⟨U,⟨ur.1,read⟩,fun p y pr yr => ⟨?_,introRow p y pr yr⟩⟩
  intro py
  obtainₛ X,x := ⟪r ∈ R | rd_entry0_sat_l(r,y,D) ∨
    ∃ q ∈ R, rd_entry0_sat_l(r,q,E) ∧ rd_entry0_sat_l(q,y,U)⟫
  refine ((x p).mp (((read p y).mp py).2.2 X
    (fun r rr h => (x r).mpr ⟨rr,.inl h⟩) ?_)).2
  intro r rr q qr rq qx
  exact (x r).mpr ⟨rr,.inr ⟨q,qr,rq,introRow q y qr yr ((x q).mp qx).2⟩⟩

theorem vp_program_chart_exists (w R θ F P a b t u : M.Domain) :
    ∃U,VpProgramChart Z w R θ F P a b t u U∧GhPrograms Z w R θ F P a b t u U := by
  obtainₛ D,dr,d := ⟪p,y ∈ R | GhEmit(w,R,a,p,y)⟫ using I
  obtainₛ E,er,e := ⟪p,q ∈ R | GhGo(w,R,θ,F,P,a,b,t,u,p,q)⟫ using I
  obtain ⟨U,ur,h⟩ := vp_reach_chart_exists Z R D E
  refine ⟨U,⟨D,E,⟨dr.1,er.1,d,e⟩,ur⟩,fun p y pr yr => (h p y pr yr).trans (or_congr
    ⟨fun m => ((d p y).mp m).2.2,fun m => (d p y).mpr ⟨pr,yr,m⟩⟩ ?_)⟩
  exact ⟨fun ⟨q,qr,g,r⟩ => ⟨q,qr,((e p q).mp g).2.2,r⟩,
    fun ⟨q,qr,g,r⟩ => ⟨q,qr,(e p q).mpr ⟨pr,qr,g⟩,r⟩⟩

include Z in
theorem vp_graph_eq_of_read {A B : M.Domain}
    (pa : ∀s,M.mem s A→ ∃p y,KPair_d M s p y)
    (pb : ∀s,M.mem s B→ ∃p y,KPair_d M s p y)
    (read : ∀p y,Rd_entry_d p y A↔Rd_entry_d p y B) : A=B := by
  apply Z.1.eq_of_same_members
  intro s
  constructor
  · intro sa
    obtain ⟨p,y,pair⟩ := pa s sa
    obtain ⟨r,rp,rb⟩ := (read p y).mp ⟨s,pair,sa⟩
    exact kpair_unique_l M Z.1 rp pair ▸ rb
  · intro sb
    obtain ⟨p,y,pair⟩ := pb s sb
    obtain ⟨r,rp,ra⟩ := (read p y).mpr ⟨s,pair,sb⟩
    exact kpair_unique_l M Z.1 rp pair ▸ ra

theorem vp_program_chart_unique {w R θ F P a b t u U U' : M.Domain}
    (c : VpProgramChart Z w R θ F P a b t u U) (c' : VpProgramChart Z w R θ F P a b t u U') : U=U' := by
  obtain ⟨D,E,edges,rows⟩ := c
  obtain ⟨D',E',edges',rows'⟩ := c'
  obtain rfl := vp_graph_eq_of_read Z edges.1 edges'.1 (fun p y=>(edges.2.2.1 p y).trans (edges'.2.2.1 p y).symm)
  obtain rfl := vp_graph_eq_of_read Z edges.2.1 edges'.2.1 (fun p y=>(edges.2.2.2 p y).trans (edges'.2.2.2 p y).symm)
  exact vp_graph_eq_of_read Z rows.1 rows'.1 (fun p y=>(rows.2 p y).trans (rows'.2 p y).symm)

#print axioms vp_response_chart_exists
#print axioms vp_program_chart_exists
#print axioms vp_program_chart_unique
end UltimateL.RouteCol

