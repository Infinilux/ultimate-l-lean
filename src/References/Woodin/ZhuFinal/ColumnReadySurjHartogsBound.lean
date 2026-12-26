import ColumnReadyEncodedOrderCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2600000

set_predicate VpEncodedValue / vp_encoded_value_m (w R f g V p a F κ D T α) in M :=
  ⟪∃C∈T,∃W∈T,∃H∈T,VpEncodedOrderRead(w,R,f,g,V,p,a,F,κ,D,C,W)∧VpFullNorm(C,W,α,H)⟫
theorem vp_encoded_value_delta {n} (w R f g V p a F κ D T α : Term n) :
    (vp_encoded_value_m w R f g V p a F κ D T α).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (vp_encoded_order_read_delta ..) (vp_full_norm_delta ..))))

set_predicate VpEncodedMapRow / vp_encoded_map_row_m (w R f g V a F κ D T ζ o z) in M satisfies vp_encoded_map_row_read :=
  ⟪∃p∈R,∃i∈ζ,kpair0_sat_l(z,p,i)∧(VpEncodedValue(w,R,f,g,V,p,a,F,κ,D,T,i)∨
    (GhEqual(i,o)∧∀j∈ζ,¬VpEncodedValue(w,R,f,g,V,p,a,F,κ,D,T,j)))⟫
theorem vp_encoded_map_row_delta {n} (w R f g V a F κ D T ζ o z : Term n) :
    (vp_encoded_map_row_m w R f g V a F κ D T ζ o z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (vp_encoded_value_delta ..)
    (.conj (.atom ..) (.forallMem _ (.neg (vp_encoded_value_delta ..)))))))

include Z in
/-- A real code cannot have two distinct ordinal norms even when
the larger carrier holds more possible norm witnesses. -/
theorem vp_encoded_value_unique {w R f g V p a F κ D T α η : M.Domain}
    (one : VpEncodedValue w R f g V p a F κ D T α)
    (two : VpEncodedValue w R f g V p a F κ D T η) : α=η := by
  obtain ⟨C,_,W,_,H,_,read,norm⟩ := one
  obtain ⟨C',_,W',_,H',_,read',norm'⟩ := two
  obtain ⟨rfl,rfl⟩ := vp_encoded_order_unique Z read read'
  exact vp_full_norm_unique Z norm norm'

/-- If every ordinal below ζ injects into κ, the actual Ready
carrier's real-surjection onto κ extends to one onto ζ (when ζ is
a limit below β). All norm witnesses are gathered in ONE actual
J_ζ of a smaller fixed rud base, no collection or DC in the carrier. -/
theorem vp_ready_surj_by_hartogs_bound {w R A S U β κ ζ F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kβ : M.mem κ β) (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ) (wζ : M.mem w ζ)
    (fU : M.mem F U) (ff : M.IsSetFunctionFromTo I F R κ) (fo : M.IsSetSurjectiveOnto I F R κ)
    (bound : ∀α,M.mem α ζ→M.CardinalLessOrEqual I α κ) :
    ∃G,M.mem G U∧M.IsSetFunctionFromTo I G R ζ∧M.IsSetSurjectiveOnto I G R ζ := by
  have trU := ja_transitive_l S K₁ seed.transitive lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed trU su ready
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real rud rU
  have kU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 κ kβ
  have zU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 ζ zβ
  obtain ⟨D,G,f,g,V,a,dU,gU,fiU,giU,vU,ar,prod,_,univ⟩ :=
    vp_ready_ordinal_relation_universal Z real ad seed lim lev su ready kU fU (lim.1.mem kβ) ff fo
  have aU := trU R rU a ar
  obtain ⟨i,iβ,B,jB,keep⟩ := gh_support_finite Z lim lev [w,R,D,G,f,g,V,a,κ,ζ]
    (by simp [wU,rU,dU,gU,fiU,giU,vU,aU,kU,zU])
  have trB := ja_transitive_l S K₁ seed.transitive jB.2
  have bU := ja_mem_l S K₁ iβ jB.2 lev.2
  have cross := limit_cross_values_of_native Z lim.1 trU su
    (ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2) ready.2.1
  have wβ := lim.1.transitive ζ zβ w wζ
  obtain ⟨T,tU,jT⟩ := cross B bU w wβ
  have trT := ja_transitive_l B K₁ trB jT
  let levT : Ja_d B w T := ⟨real.1.isOrdinal K,jT⟩
  have wlim := real.1.isLimitOrdinal K
  have rudT := plain_jensen_limit_rud Z wlim levT
  have kt u (h : u∈[w,R,D,G,f,g,V,a,κ,ζ]) : M.mem u T := ja_seed_l B K₁ jT u (keep u h)
  obtain ⟨Tstar,tsU,jstar⟩ := cross T tU ζ zβ
  have trstar := ja_transitive_l T K₁ trT jstar
  have tstar x (xt : M.mem x T) : M.mem x Tstar := ja_seed_l T K₁ jstar x xt
  have existsVal α (az : M.mem α ζ) : ∃p,M.mem p R∧VpEncodedValue w R f g V p a G κ D Tstar α := by
    obtain ⟨p,C,W,H,pr,coded,norm⟩ := vp_encoded_order_covers Z prod univ (zlim.1.mem az) (bound α az)
    obtain ⟨C',W',cT,wt,coded'⟩ := vp_encoded_order_at_limit Z trB wlim levT
      (kt R (by simp)) (kt w (by simp)) (kt f (by simp)) (kt g (by simp))
      (kt V (by simp)) (kt a (by simp)) (kt G (by simp)) (kt κ (by simp)) (kt D (by simp)) pr
    obtain ⟨rfl,rfl⟩ := vp_encoded_order_unique Z coded coded'
    have aT := trT ζ (kt ζ (by simp)) α az
    obtain ⟨Q,qT,pq⟩ := rudT.exists_l K .prod cT aT cT
    have pp p' : M.mem p' Q↔∃x,M.mem x C∧∃j,M.mem j α∧KPair_d M p' x j := by
      refine (pq p').trans ?_
      exact ⟨fun ⟨x,j,xc,ja,pair⟩=>⟨x,xc,j,ja,pair⟩,fun ⟨x,xc,j,ja,pair⟩=>⟨x,j,xc,ja,pair⟩⟩
    have hf := fn0_function_l K norm.2.1
    obtain ⟨b,B',H',suc,jB',hB',pref⟩ := vp_prefix_at_stage Z trT cT wt aT qT pp
      norm.1 hf norm.2.2.1 (vp_full_norm_compare norm)
    have bζ := gh_native_jensen_index_below Z zlim az suc
    have hstar := ja_mono_l T K₁ (zlim.1.transitive.memberSubset bζ) jB' jstar H' hB'
    have eq : H'=H := by
      have read := vp_prefix_exact Z norm.1 (fun _=>id) norm.1 hf norm.2.2.1 (vp_full_norm_compare norm) pref
      apply Z.1.eq_of_same_members _ _ fun x=>?_
      constructor
      · intro xH'
        obtain ⟨u,_,j,_,pair⟩ := pref.1 x xH'
        obtain ⟨y,yp,yH⟩ := ((read u j).mp ⟨x,pair,xH'⟩).1
        exact (kpair_unique_l M Z.1 pair yp).symm ▸ yH
      · intro xH
        obtain ⟨u,j,pair⟩ := hf.1.1 x xH
        obtain ⟨y,yp,yH⟩ := (read u j).mpr ⟨⟨x,pair,xH⟩,hf.output_mem_of_pairMember ⟨x,pair,xH⟩⟩
        exact (kpair_unique_l M Z.1 pair yp).symm ▸ yH
    exact ⟨p,pr,C,tstar C cT,W,tstar W wt,H,eq ▸ hstar,coded,norm⟩
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have oζ := zlim.1.transitive w wζ o ow
  have oU := trU ζ zU o oζ
  obtain ⟨Q,qU,pq⟩ := rud.exists_l K .prod rU zU rU
  let φ : Delta0UnarySchema 12 := {
    code := closedₛ vp_encoded_map_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest
    delta0 := deltaₛ vp_encoded_map_row_delta .. }
  let ρ : Env M 12 := ⟨fun i=>[w,R,f,g,V,a,G,κ,D,Tstar,ζ,o].get i,fun _=>w⟩
  obtain ⟨L,lU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases fiU (Fin.cases giU (Fin.cases vU (Fin.cases aU
      (Fin.cases gU (Fin.cases kU (Fin.cases dU (Fin.cases tsU (Fin.cases zU (Fin.cases oU (fun i=>i.elim0)))))))))))))
  have sat z : M.mem z L↔M.mem z Q∧VpEncodedMapRow w R f g V a G κ D Tstar ζ o z := by
    rw [law];simp only [schema_read,φ];rw [vp_encoded_map_row_read Z.1 Z];rfl
  have edge p j : Rd_entry_d p j L↔M.mem p R∧M.mem j ζ∧
      (VpEncodedValue w R f g V p a G κ D Tstar j∨j=o∧∀b,M.mem b ζ→¬VpEncodedValue w R f g V p a G κ D Tstar b) := by
    constructor
    · rintro ⟨z,pair,zL⟩
      obtain ⟨_,p',pr,j',jζ,pair',h⟩ := (sat z).mp zL
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨pr,jζ,h⟩
    · rintro ⟨pr,jζ,h⟩
      obtain ⟨z,pair⟩ := I.total p j
      exact ⟨z,pair,(sat z).mpr ⟨(pq z).mpr ⟨p,j,pr,jζ,pair⟩,p,pr,j,jζ,pair,h⟩⟩
  have total p (pr : M.mem p R) : ∃j,M.mem j ζ∧Rd_entry_d p j L := by
    by_cases h : ∃j,M.mem j ζ∧VpEncodedValue w R f g V p a G κ D Tstar j
    · obtain ⟨j,jζ,v⟩ := h
      exact ⟨j,jζ,(edge p j).mpr ⟨pr,jζ,.inl v⟩⟩
    · exact ⟨o,oζ,(edge p o).mpr ⟨pr,oζ,.inr ⟨rfl,fun b bζ h'=>h ⟨b,bζ,h'⟩⟩⟩⟩
  have single p i j (pi : Rd_entry_d p i L) (pj : Rd_entry_d p j L) : i=j := by
    obtain ⟨_,iζ,u⟩ := (edge p i).mp pi
    obtain ⟨_,jζ,v⟩ := (edge p j).mp pj
    rcases u with u|⟨rfl,u⟩
    · rcases v with v|⟨rfl,v⟩
      · exact vp_encoded_value_unique Z u v
      · exact (v i iζ u).elim
    · rcases v with v|⟨rfl,_⟩
      · exact (u j jζ v).elim
      · rfl
  have lf : M.IsSetFunctionFromTo I L R ζ := by
    refine ⟨⟨?_,single⟩,?_,total⟩
    · intro z zl
      obtain ⟨_,p,_,i,_,pair,_⟩ := (sat z).mp zl
      exact ⟨p,i,pair⟩
    · intro p
      exact ⟨fun pr=>by obtain ⟨i,_,pi⟩ := total p pr;exact ⟨i,pi⟩,fun ⟨i,pi⟩=>((edge p i).mp pi).1⟩
  exact ⟨L,lU,lf,fun j jζ=>by
    obtain ⟨p,pr,v⟩ := existsVal j jζ
    exact ⟨p,pr,(edge p j).mpr ⟨pr,jζ,.inl v⟩⟩⟩

#print axioms vp_encoded_value_unique
#print axioms vp_ready_surj_by_hartogs_bound
end UltimateL.RouteCol

