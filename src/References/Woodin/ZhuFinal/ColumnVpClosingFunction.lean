import ColumnVpGrowingClock
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpClosingNext / vpClosingNext_m (w F T K' a b) in M using I,Z.1 :=
  ⟪a∈b∧∃X Y B,rd_entry0_sat_l(a,X,F)∧rd_entry0_sat_l(b,Y,F)∧fc_step_sat_l(w,T,K',X,B)∧B⊆Y⟫

noncomputable def VpClosingLeast (w F T K' a b : M.Domain) : Prop :=
  VpClosingNext Z w F T K' a b∧∀c,M.mem c b→¬VpClosingNext Z w F T K' a c

theorem vp_closing_least_unique {w F T K' θ a b c : M.Domain} 
    (oθ : M.IsOrdinal θ) (bθ : M.mem b θ) (cθ : M.mem c θ)
    (one : VpClosingLeast Z w F T K' a b) (two : VpClosingLeast Z w F T K' a c) : b=c := by
  rcases oθ.wellOrder.linear.compare b bθ c cθ with eq|bc|cb
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (two.2 b bc one.1).elim
  · exact (one.2 c cb two.1).elim

/-- On a true growing chart, the least next ordinal containing all
one-step outputs defines an actual total strictly progressing function. -/
theorem vp_closing_function {B P θ F D w κ S T Q K' : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (stages : ∀a X,Rd_entry_d a X F→M.CardinalLessOrEqual I X κ)
    (space : Fseq_space_d I w D S) (prod : M.IsCartesianProduct I Q T S)
    (kf : M.IsSetFunctionFromTo I K' Q D) (tc : M.CardinalLessOrEqual I T κ) :
    ∃H,M.IsSetFunctionFromTo I H θ θ∧
      ∀a b,Rd_entry_d a b H→VpClosingNext Z w F T K' a b := by
  have hit (a : M.Domain) (aθ : M.mem a θ) : ∃b,M.mem b θ∧VpClosingNext Z w F T K' a b := by
    obtain ⟨X,ax⟩ := (rec.1.2.2 a).mp aθ
    have xd : M.MemberSubset X D := fun x xx=>(read x).mpr ⟨a,X,ax,xx⟩
    obtain ⟨Y,step,yd⟩ := ZF.fc_step_exists_l I Z kf xd
    have yc := ZF.fc_step_bound_l I Z hw inf space prod kf tc xd (stages a X ax) step
    obtain ⟨c,W,cθ,cW,yw⟩ := vp_growing_small_bounded Z rec read reg κθ yc yd
    rcases rec.1.1.wellOrder.linear.compare a aθ c cθ with eq|ac|ca
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      obtain ⟨b,bθ,ab⟩ := limit a aθ
      obtain ⟨U,bu⟩ := (rec.1.2.2 b).mp bθ
      exact ⟨b,bθ,ab,X,U,Y,ax,bu,step,fun y yY=>(vp_grow_chart_mono Z rec cW bu ab).2 y (yw y yY)⟩
    · exact ⟨c,cθ,ac,X,W,Y,ax,cW,step,yw⟩
    · obtain ⟨b,bθ,ab⟩ := limit a aθ
      obtain ⟨U,bu⟩ := (rec.1.2.2 b).mp bθ
      have cb := rec.1.1.wellOrder.linear.trans c cθ a aθ b bθ ca ab
      exact ⟨b,bθ,ab,X,U,Y,ax,bu,step,fun y yY=>(vp_grow_chart_mono Z rec cW bu cb).2 y (yw y yY)⟩
  let ρ : Env M 4 := ⟨fun i=>[w,F,T,K'].get i,fun _=>w⟩
  let φ : BinarySchema 4 := ⟨closedₛ[by
    refine ⟨vpClosingNext_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl, ?_⟩
    exact ⟨⟨rfl,rfl⟩,vpClosingNext_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩]
    .conj (vpClosingNext_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)
      (Formula.forallMem .newest (.neg (vpClosingNext_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 2) .newest)))⟩
  have sat a b : φ.denote ρ a b ↔ VpClosingLeast Z w F T K' a b := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,vpClosingNext_sat_l Z]
    rfl
  obtain ⟨H,hf,hr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=θ) (target:=θ) (by
    intro a aθ
    obtain ⟨b,bθ,hb⟩ := hit a aθ
    let τ : Env M 5 := ρ.push a
    let ψ : UnarySchema 5 := ⟨closedₛ[vpClosingNext_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
      vpClosingNext_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
    have ψread c : ψ.denote τ c↔VpClosingNext Z w F T K' a c := by
      simp only [ψ,τ,ρ,schema_eval,vpClosingNext_sat_l Z]; rfl
    obtain ⟨L,l⟩ := ZF.separation_exists_d Z ψ τ θ
    have lr c : M.mem c L↔M.mem c θ∧VpClosingNext Z w F T K' a c := (l c).trans (and_congr_right fun _=>ψread c)
    obtain ⟨c,cl,least⟩ := KP.mem_minimal_exists_d K ⟨b,(lr b).mpr ⟨bθ,hb⟩⟩
    have cθ := ((lr c).mp cl).1
    have good : VpClosingLeast Z w F T K' a c := ⟨((lr c).mp cl).2,fun e ec h=>least e ((lr e).mpr ⟨rec.1.1.transitive c cθ e ec,h⟩) ec⟩
    exact ⟨c,(sat a c).mpr good⟩) (by
    intro a aθ b c hb hc
    have bound e (h : VpClosingLeast Z w F T K' a e) : M.mem e θ := by
      obtain ⟨_,_,Y,_,_,eY,_,_⟩ := h.1
      exact (rec.1.2.2 e).mpr ⟨Y,eY⟩
    exact vp_closing_least_unique Z rec.1.1 (bound b ((sat a b).mp hb)) (bound c ((sat a c).mp hc)) ((sat a b).mp hb) ((sat a c).mp hc)) (by
    intro a b aθ hb
    obtain ⟨_,_,Y,_,_,bY,_,_⟩ := ((sat a b).mp hb).1
    exact (rec.1.2.2 b).mpr ⟨Y,bY⟩)
  exact ⟨H,hf,fun a b ab=>((sat a b).mp ((hr a b).mp ab).2).1⟩

#print axioms vp_closing_function
end UltimateL.RouteCol

