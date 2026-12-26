import ColumnReadyCollapseStage
import ColumnReadyUniformNormBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000

theorem vp_coll_full_at_stage {T D E r l X h b V : M.Domain}
    (tt : M.TransitiveSet T) (dt : M.mem D T) (et : M.mem E T)
    (rt : M.mem r T) (lt : M.mem l T)
    (ol : M.IsOrdinal l) (suc : M.SuccessorOf b l) (jV : Relative.Ja_value_d T b V)
    (rf : M.IsSetFunctionFromTo I r D l)
    (hf : M.IsSetFunctionFromTo I h D X) (onto : M.IsSetSurjectiveOnto I h D X)
    (down : ∀x y i j,Rd_entry_d x i r→Rd_entry_d y j r→Rd_entry_d y x E→M.mem j i)
    (collapse : ∀x u,Rd_entry_d x u h→∀v,M.mem v u↔∃y,M.mem y D∧Rd_entry_d y x E∧Rd_entry_d y v h) :
    M.mem h V∧M.mem X V := by
  obtain ⟨c,C,W,F,sc,jC,wC,fC,pref⟩ := vp_coll_prefix_at_stage Z tt dt et rt lt ol rf hf down collapse
  obtain rfl := Z.1.eq_of_same_members _ _ fun x=>(sc x).trans (suc x).symm
  obtain rfl := ja_value_unique_l T K₁ jC jV
  have full x u : Rd_entry_d x u F ↔ Rd_entry_d x u h := by
    rw [vp_coll_prefix_exact Z ol rf hf down collapse pref]
    exact ⟨fun p=>p.2,fun xu=>by
      obtain ⟨i,il,xi⟩ := rf.2.2 x (hf.input_mem_of_pairMember xu)
      exact ⟨⟨i,il,xi⟩,xu⟩⟩
  have eq : F=h := Z.1.eq_of_same_members _ _ fun p=>by
    constructor
    · intro pf
      obtain ⟨x,xd,u,uw,pair⟩ := pref.1 p pf
      obtain ⟨q,pair',qh⟩ := (full x u).mp ⟨p,pair,pf⟩
      exact (kpair_unique_l M Z.1 pair' pair) ▸ qh
    · intro ph
      obtain ⟨x,u,pair⟩ := hf.1.1 p ph
      obtain ⟨q,pair',qf⟩ := (full x u).mpr ⟨p,pair,ph⟩
      exact (kpair_unique_l M Z.1 pair' pair) ▸ qf
  have hv : M.mem h C := eq ▸ fC
  obtain ⟨B,jB⟩ := ja_value_exists_l T K₁ l
  have step := jh_step_spec_l K₁ (ja_successor_l T K₁ ol suc jB jV)
  obtain ⟨Y,yV,range⟩ := step.1.exists_l K .range hv hv hv
  have e : Y=X := Z.1.eq_of_same_members _ _ fun y=>
    ⟨fun yy=>by obtain ⟨x,xy⟩ := (range y).mp yy;exact hf.output_mem_of_pairMember xy,
      fun yx=>by obtain ⟨x,_,xy⟩ := onto y yx;exact (range y).mpr ⟨x,xy⟩⟩
  exact ⟨hv,e ▸ yV⟩

/-- Every graph over an ordinal λ with a genuine rank assignment into
λ has its actual collapse and the collapse map in ONE fixed member of
the original Ready carrier. This holds uniformly for all relation codes
on subsets of λ, not merely for selected proofs or elements. -/
theorem vp_ready_uniform_ordinal_collapse {w R A S U β l F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (lb : M.mem l β) (fU : M.mem F U)
    (fn : M.IsSetFunctionFromTo I F R l) (fo : M.IsSetSurjectiveOnto I F R l) :
    ∃V,M.mem V U∧M.TransitiveSet V∧∀D E r X h,
      M.MemberSubset D l→
      (∀p,M.mem p E→∃x y,M.mem x l∧M.mem y l∧KPair_d M p x y)→
      (∀p,M.mem p r→∃x y,M.mem x l∧M.mem y l∧KPair_d M p x y)→
      M.IsSetFunctionFromTo I r D l→
      M.IsSetFunctionFromTo I h D X→M.IsSetSurjectiveOnto I h D X→
      (∀x y i j,Rd_entry_d x i r→Rd_entry_d y j r→Rd_entry_d y x E→M.mem j i)→
      (∀x u,Rd_entry_d x u h→∀v,M.mem v u↔∃y,M.mem y D∧Rd_entry_d y x E∧Rd_entry_d y v h)→
      M.mem h V∧M.mem X V := by
  have ol := lim.1.mem lb
  have lU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 l lb
  obtain ⟨P,G,pU,_,pp,_,_⟩ := vp_ready_ordinal_power Z real ad seed lim lev su ready lU fU ol fn fo
  obtain ⟨Q,P',G',qU,p'U,_,prod,p'p,_,_⟩ :=
    vp_ready_ordinal_square_power Z real ad seed lim lev su ready lU fU ol fn fo
  obtain ⟨i,ib,T,lt,keep⟩ := gh_support_finite Z lim lev [P,P',l] (by simp [pU,p'U,lU])
  have tU := ja_mem_l S K₁ ib lt.2 lev.2
  have tt := ja_transitive_l S K₁ seed.transitive lt.2
  have trU := ja_transitive_l S K₁ seed.transitive lev.2
  have cross := limit_cross_values_of_native Z lim.1 trU su
    (ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2) ready.2.1
  obtain ⟨b,suc⟩ := KP.exists_successor K l
  have bb := gh_native_jensen_index_below Z lim lb suc
  obtain ⟨V,vU,jV⟩ := cross T tU b bb
  refine ⟨V,vU,ja_transitive_l T K₁ tt jV,?_⟩
  intro D E r X h Ds Es rs rf hf onto down coll
  have dt := tt P (keep P (by simp)) D ((pp D).mpr Ds)
  have sub B (bs : ∀p,M.mem p B→∃x y,M.mem x l∧M.mem y l∧KPair_d M p x y) :
      M.MemberSubset B Q := fun p hp=>by
    obtain ⟨x,y,xl,yl,pair⟩ := bs p hp
    exact (prod p).mpr ⟨x,xl,y,yl,pair⟩
  have et := tt P' (keep P' (by simp)) E ((p'p E).mpr (sub E Es))
  have rt := tt P' (keep P' (by simp)) r ((p'p r).mpr (sub r rs))
  exact vp_coll_full_at_stage Z tt dt et rt (keep l (by simp)) ol suc jV rf hf onto down coll

#print axioms vp_coll_full_at_stage
#print axioms vp_ready_uniform_ordinal_collapse
end UltimateL.RouteCol

