import ColumnReadyWadgeSurj
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1900000

set_predicate VpDirectRed / vp_direct_red_m (w R F U V E d A B) in M using Z.1 :=
 ⟪∃ k∈R,GhReadyMap(w,R,F,U,V,E,d,k) ∧ ∀x∈R,∀y∈R,
    Decodes(w,F,U,V,E,d,k,x,y,y)→(x∈A↔y∈B)⟫
theorem vp_direct_red_delta {n} (w R F U V E d A B : Term n) :
    (vp_direct_red_m w R F U V E d A B).IsDelta0 :=
  .existsMem _ (.conj (ghReadyMap_delta ..) (.forallMem _ (.forallMem _ (.imp (decodes_delta ..) (.iff (.mem _ _) (.mem _ _))))))

theorem vp_direct_red_iff {b : Basis M} {R A B : M.Domain} (basis : b.Valid Z R) :
    VpDirectRed b.w R b.T b.U b.V b.E b.d A B ↔ WadgeRed (D:=M) b.w R A B := by
  constructor
  · rintro ⟨k,_,good,law⟩
    obtain ⟨h,cont,read⟩ := gh_good_map_graph (b:=b) Z good
    exact ⟨h,(gh_continuous_iff_prefix_map Z basis.reals basis.finite).mp cont,
      fun x xr y yr xy=>law x xr y yr ((read x xr y yr).mpr xy)⟩
  · rintro ⟨h,map,law⟩
    obtain ⟨k,kr,good,read⟩ := gh_good_map_code Z basis
      ((gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr map)
    exact ⟨k,kr,good,fun x xr y yr rd=>law x xr y yr ((read x xr y yr).mp rd)⟩

set_predicate VpWadgePair / vp_wadge_pair_m (w R F U V E d G p) in M using Z.1 satisfies vp_wadge_pair_read :=
  ⟪∃ A∈G, ∃ B∈G, kpair0_sat_l(p,A,B) ∧ VpDirectRed(w,R,F,U,V,E,d,A,B) ∧
    ¬VpDirectRed(w,R,F,U,V,E,d,B,A)⟫
theorem vp_wadge_pair_delta {n} (w R F U V E d G p : Term n) :
    (vp_wadge_pair_m w R F U V E d G p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (vp_direct_red_delta ..) (.neg (vp_direct_red_delta ..)))))

theorem vp_wadge_rel_in_ready {w R A S U β G : M.Domain}
    (real : Baire_d I w R) (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U) :
    ∃ C,M.mem C U ∧ ∀X Y,M.mem X G→M.mem Y G→
      (Rd_entry_d X Y C ↔ WadgeStrict w R X Y) := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,b,eq,basis,carried⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  obtain ⟨Q,qU,prod⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .prod gU gU gU
  let φ : Delta0UnarySchema 8 :=
    { code := closedₛ vp_wadge_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
      delta0 := deltaₛ vp_wadge_pair_delta .. }
  let ρ : Env M 8 := ⟨fun i=>[b.w,R,b.T,b.U,b.V,b.E,b.d,G].get i,fun _=>R⟩
  obtain ⟨C,cU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qU φ ρ
    (Fin.cases carried.1 (Fin.cases rU (Fin.cases carried.2.1 (Fin.cases carried.2.2.1
      (Fin.cases carried.2.2.2.1 (Fin.cases carried.2.2.2.2.1
        (Fin.cases carried.2.2.2.2.2 (Fin.cases gU (fun i=>i.elim0)))))))))
  have read p : M.mem p C ↔ M.mem p Q∧VpWadgePair b.w R b.T b.U b.V b.E b.d G p := by
    rw [law]
    simp only [schema_read,φ,vp_wadge_pair_read Z Z]
    rfl
  refine ⟨C,cU,?_⟩
  rw [←eq]
  intro X Y xG yG
  constructor
  · rintro ⟨p,pair,pc⟩
    obtain ⟨_,X',_,Y',_,pp,xy,yx⟩ := (read p).mp pc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pp
    exact ⟨(vp_direct_red_iff Z basis).mp xy,fun r=>yx ((vp_direct_red_iff Z basis).mpr r)⟩
  · rintro ⟨xy,yx⟩
    obtain ⟨p,pair⟩ := I.total X Y
    exact ⟨p,pair,(read p).mpr ⟨(prod p).mpr ⟨X,Y,xG,yG,pair⟩,X,xG,Y,yG,pair,
      (vp_direct_red_iff Z basis).mpr xy,fun r=>yx ((vp_direct_red_iff Z basis).mp r)⟩⟩

#print axioms vp_wadge_rel_in_ready
end UltimateL.RouteCol
