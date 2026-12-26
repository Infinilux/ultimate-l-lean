import ColumnVpODCountedSubset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 300000

set_predicate VpODBadPick / vpODBadPick_m (p a d y) in M using J,Z,Z.1 :=
  ⟪y⊆a ∧ ¬ob_sat_l(p,y) ∧ ∃ b q,kpair0_sat_l(b,p,d) ∧ Ob_eval_d(q,b,y) ∧
    ∀ r∈q,∀ z,z⊆a→¬ob_sat_l(p,z)→¬Ob_eval_d(r,b,z)⟫

theorem vp_od_bad_pick {p a d : M.Domain}
    (bad : ∃ y,M.MemberSubset y a∧¬Ob_d p y∧∃ b,KPair_d M b p d∧Ob_d b y) :
    ∃ y,VpODBadPick Z p a d y := by
  obtain ⟨y,sub,no,b,pair,ob⟩ := bad
  obtainₛ Y,pY := ⟪𝒫(a)⟫
  obtainₛ E,er := ⟪{d,d}⟫
  obtainₛ W,wW := ⟪E ∪ Y⟫
  obtainₛ P,_rel,pr := ⟪e,z∈W | e=d∧z∈Y∧¬ob_sat_l(p,z)⟫ using J
  have dw : M.mem d W := (wW d).mpr (.inl ((er d).mpr (.inl rfl)))
  have yy : M.mem y Y := (pY y).mpr sub
  have yw : M.mem y W := (wW y).mpr (.inr yy)
  obtain ⟨z,zY,dz,c,q,cp,qz,least⟩ := degree_od_pick Z (S:=p) (P:=P) (Y:=Y) (d:=d)
    ⟨y,yy,(pr d y).mpr ⟨dw,yw,rfl,yy,no⟩,b,pair,ob⟩
  refine ⟨z,(pY z).mp zY,((pr d z).mp dz).2.2.2.2,c,q,cp,qz,?_⟩
  intro r rq u us un ru
  have uy := (pY u).mpr us
  exact least r rq u uy ((pr d u).mpr ⟨dw,(wW u).mpr (.inr uy),rfl,uy,un⟩) ru

theorem vp_od_bad_pick_unique {p a d y z : M.Domain}
    (hy : VpODBadPick Z p a d y) (hz : VpODBadPick Z p a d z) : y=z := by
  obtain ⟨ys,yn,b,q,pair,qy,least⟩ := hy
  obtain ⟨zs,zn,c,r,pair',rz,least'⟩ := hz
  obtain rfl := kpair_unique_l M Z.1 pair pair'
  have oq : M.IsOrdinal q := qy.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  have or : M.IsOrdinal r := rz.elim (fun _ h=>od_eval_ordinal_l J Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
  · exact ob_eval_unique_l J Z qy (eq.symm ▸ rz)
  · exact (least' q lt y ys yn qy).elim
  · exact (least r gt z zs zn rz).elim

set_predicate VpODVote / vpODVote_m (p a D U i) in M using J,Z,Z.1 :=
  ⟪∃ B∈U,∀ d,d∈B↔d∈D ∧ ∃y,VpODBadPick(p,a,d,y) ∧ i∈y⟫
set_predicate VpODLimit / vpODLimit_m (p a D U Y) in M using J,Z,Z.1 :=
  ⟪∀ i,i∈Y↔i∈a ∧ VpODVote(p,a,D,U,i)⟫

theorem vp_od_limit {p a D U : M.Domain}
    (oa : M.IsOrdinal a) (odD : Ob_d p D) (odU : Ob_d p U) :
    ∃ Y,Ob_d p Y∧VpODLimit Z p a D U Y := by
  obtainₛ Y,yr := ⟪i∈a | VpODVote(p,a,D,U,i)⟫
  refine ⟨Y,?_,yr⟩
  let ρ : Env M 4 := ⟨fun i=>[p,a,D,U].get i,fun _=>p⟩
  let φ : UnarySchema 4 := ⟨closedₛ (vpODLimit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p) (Fin.cases (ob_ordinal_l Z p oa)
    (Fin.cases odD (Fin.cases odU (fun i=>i.elim0)))))
  intro V
  have rd : φ.denote ρ V ↔ VpODLimit Z p a D U V := by
    simp only [φ,schema_eval,vpODLimit_sat_l Z]
    rfl 
  exact rd.trans ⟨fun h=>Z.1.eq_of_same_members V Y (fun i=>(h i).trans (yr i).symm),fun eq=>eq.symm ▸ yr⟩

#print axioms vp_od_bad_pick
#print axioms vp_od_bad_pick_unique
#print axioms vp_od_limit
end UltimateL.RouteCol
