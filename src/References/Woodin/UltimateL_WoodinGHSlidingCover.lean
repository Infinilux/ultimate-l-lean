import UltimateL_WoodinGHSlidingChain
import UltimateL_WoodinGHSlidingQuery
import UltimateL_WoodinGHStarClosureSet
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

private set_predicate GhSlideStage / ghSlideStage_m (R Q i y) in M :=
  ⟪∃ G, ∃ r ∈ R, rd_entry0_sat_l(i,G,Q) ∧ rd_entry0_sat_l(r,y,G)⟫

/-- H has an internal sequence of old charts. No assertion that
either this sequence or its union belongs to the old level. -/
def GhSlideNames (w R U H Q : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J Q w U ∧
  (∀ i F, Rd_entry_d i F Q → ∃ T, M.mem T U ∧ M.IsSetFunctionFromTo J F R T ∧
    M.IsSetSurjectiveOnto J F R T) ∧
  ∀ y, M.mem y H ↔ GhOmegaHit (M:=M) w R Q y

include Z in
set_option maxHeartbeats 1100000 in
/-- The direct union witnesses every finite tuple cofinally often. -/
theorem gh_sliding_cover {Φ : Lr_family}
    (hw : M.IsOmega w) (ts : M.TransitiveSet S) (tu : M.TransitiveSet U)
    (cat : GhSlideCatalog U D Φ) (co : M.IsCofinalOrdinalSequence J L w β)
    (qf : M.IsSetFunctionFromTo J Q w U)
    (onQ : ∀ i F, Rd_entry_d i F Q → GhSlideOn S U R β D L i F)
    (keep : ∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q → GhSlideKeep R F G) :
    ∃ H, M.MemberSubset H U ∧ GhSlideNames Z w R U H Q ∧ GhSlidingQueryCover S β U H Φ := by
  obtainₛ H,cut := ⟪y ∈ U | GhOmegaHit(w,R,Q,y)⟫
  have rows i F (ig : Rd_entry_d i F Q) :
      ∃ T, M.mem T U ∧ M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T := by
    obtain ⟨_,_,_,_,_,_,_,T,tu',_,_,_,_,_,ff,onto,_⟩ := onQ i F ig
    exact ⟨T,tu',fn0_function_l K ff,onto⟩
  have hit y : M.mem y H ↔ GhOmegaHit (M:=M) w R Q y := by
    refine ⟨fun h => ((cut y).mp h).2,fun h => (cut y).mpr ⟨?_,h⟩⟩
    obtain ⟨i,_,F,ig,r,_,ry⟩ := h
    obtain ⟨T,tU,ff,_⟩ := rows i F ig
    exact tu T tU y (ff.output_mem_of_pairMember ry)
  have adj {i j y} (jw : M.mem j w) (succ : M.SuccessorOf j i) (h : GhSlideStage R Q i y) :
      GhSlideStage R Q j y := by
    obtain ⟨G,r,rr,ig,ry⟩ := h
    obtain ⟨G',_,jg⟩ := qf.2.2 j jw
    obtain ⟨s,sr,sy⟩ := keep i j G G' succ ig jg r rr y ry
    exact ⟨G',s,sr,jg,sy⟩
  have persist : ∀ j, M.mem j w → ∀ i, M.mem i j →
      ∀ y, GhSlideStage R Q i y → GhSlideStage R Q j y := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ y, GhSlideStage R Q i y → GhSlideStage R Q j y)
    · obtainₛ D,read := ⟪j ∈ w | ∀ i ∈ j, ∀ y, GhSlideStage(R,Q,i,y) → GhSlideStage(R,Q,j,y)⟫
      exact ⟨D,read⟩
    · intro a empty i hi
      exact (empty i hi).elim
    · intro j jw ih k succ i ki y iy
      obtain ⟨k',s',kw'⟩ := hw.1.2 j jw
      have kw : M.mem k w :=
        (Z.1.eq_of_same_members k' k (fun t => (s' t).trans (succ t).symm)) ▸ kw'
      rcases (succ i).mp ki with lt|eq
      · exact adj kw succ (ih i lt y iy)
      · exact adj kw succ ((Z.1.eq_of_same_members i j eq) ▸ iy)

  have large (l : List M.Domain) (members : ∀ y ∈ l, M.mem y H) (a : M.Domain) (ab : M.mem a β) :
      ∃ i d, M.mem i w ∧ Rd_entry_d i d L ∧ M.mem a d ∧ ∀ y ∈ l, GhSlideStage R Q i y := by
    induction l with
    | nil =>
      obtain ⟨P,pr,sup⟩ := co.isLimit.2.2
      obtain ⟨d,dp,ad⟩ := (sup a).mp ab
      obtain ⟨i,id⟩ := (pr d).mp dp
      exact ⟨i,d,co.isSetFunctionFromTo.input_mem_of_pairMember id,id,ad,fun _ h => nomatch h⟩
    | cons x l ih =>
      obtain ⟨i,d,iw,id,ad,old⟩ := ih (fun y h => members y (List.mem_cons_of_mem x h))
      obtain ⟨j,jw,F,jf,r,rr,rx⟩ := (hit x).mp (members x (by simp))
      have atJ : GhSlideStage R Q j x := ⟨F,r,rr,jf,rx⟩
      have ord := hw.isOrdinal K
      rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
      · exact ⟨i,d,iw,id,ad,List.forall_mem_cons.mpr ⟨atJ,old⟩⟩
      · obtain ⟨v,vb,jv⟩ := co.isSetFunctionFromTo.2.2 j jw
        have dv := co.isIncreasing.2 i iw j jw lt d v id jv
        exact ⟨j,v,jw,jv,(co.1.1.mem vb).transitive d dv a ad,
          List.forall_mem_cons.mpr ⟨atJ,fun y h => persist j jw i lt y (old y h)⟩⟩
      · exact ⟨i,d,iw,id,ad,List.forall_mem_cons.mpr ⟨persist i iw j gt x atJ,old⟩⟩
  refine ⟨H,fun y h => ((cut y).mp h).1,⟨qf,rows,hit⟩,?_⟩
  intro l members a ab
  obtain ⟨i,d,iw,id,ad,names⟩ := large l members a ab
  obtain ⟨F,_,ig⟩ := qf.2.2 i iw
  obtain ⟨_,d',_,b,bb,C,cu,T,tu',id',db,jc,st,sub,ff,onto,closed⟩ := onQ i F ig
  obtain rfl := co.isSetFunctionFromTo.1.2 i _ _ id id'
  have tb := (co.1.1.mem bb)
  have tc := ja_transitive_l S P₀ ts jc
  have sc := sub S st
  refine ⟨b,C,T,bb,tb.transitive d db a ad,⟨tb,jc⟩,tu',?_,?_,sub,st,sc,
    gh_slide_queries Z cat cu tc sub st sc closed⟩
  · intro y yt
    obtain ⟨r,rr,ry⟩ := onto y yt
    exact (hit y).mpr ⟨i,iw,F,ig,r,rr,ry⟩
  · intro y h
    obtain ⟨G,r,_,ij,ry⟩ := names y h
    obtain rfl := qf.1.2 i _ _ ig ij
    exact (ff.bound_l ry).2

#print axioms gh_sliding_cover
end UltimateL.Intro.RankMarker
