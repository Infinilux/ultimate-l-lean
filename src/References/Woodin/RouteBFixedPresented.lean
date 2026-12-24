import RouteAUltimate
import UltimateL_WoodinGHCountableUnion
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z in
private theorem row_in_limit {R S U β V c B : M.Domain}
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (vU : M.mem V U) (cU : M.mem c U)
    (br : M.MemberSubset B R) (row : ∀ x,M.mem x R → (Rd_entry_d c x V ↔ M.mem x B)) :
    M.mem B U := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [c,V].get i,fun _=>c⟩
  obtain ⟨D,dU,dr⟩ := plain_jensen_limit_separation Z lim tr lev rU φ ρ
    (Fin.cases cU (Fin.cases vU (fun i=>i.elim0)))
  have eq : D=B := Z.1.eq_of_same_members D B (fun x=>by
    rw [dr];simp only [schema_read,φ,rd_entry0_sat_l Z.1]
    change (M.mem x R ∧ Rd_entry_d c x V) ↔ M.mem x B
    exact ⟨fun h=>(row x h.1).mp h.2,fun h=>⟨br x h,(row x (br x h)).mpr h⟩⟩)
  exact eq ▸ dU

theorem rank_in_first_cut {w R S A β U P α rank ζ : M.Domain}
    (real : Baire_d J w R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U) (sU : M.mem S U) (ready : GhReadyAt S U sU)
    (rw : RankedWadge (D:=M) w R P α rank) (cut : FirstOmitted U P rank ζ)
    (oz : M.IsOrdinal ζ) {B γ} (bU : M.mem B U) (bP : M.mem B P)
    (bγ : Rd_entry_d B γ rank) : M.mem γ ζ := by
  have tr := seed.transitive
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) tr lev.2
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  obtain ⟨pow,oa,fn,onto,cmp⟩ := rw
  have γα := (fn.bound_l bγ).2
  rcases KP.ordinal_trichotomy_l K (oa.mem γα) oz with eq|low|high
  · exact (cut.2 ⟨B,bU,bP,eq ▸ bγ⟩).elim
  · exact low
  · have zα := oa.transitive γ γα ζ high
    obtain ⟨C,cP,cζ⟩ := onto ζ zα
    have cr := (pow C).mp cP
    obtain ⟨V,T,vU,_,table⟩ := gh_ready_real_table Z real seed ut sU ready bU
    obtain ⟨t,tR,row⟩ := table.1 C cr (.inl ((cmp C cP B bP ζ zα γ γα cζ bγ).mpr high))
    exact (cut.2 ⟨C,row_in_limit Z lim tr lev rU vU (ut R rU t tR) cr row,cP,cζ⟩).elim

theorem presented_omega_block_union {w R θ D U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (df : M.IsSetFunctionFromTo J D w U)
    (sub : ∀ i B,Rd_entry_d i B D → M.MemberSubset B R)
    (pres : ∀ i B,Rd_entry_d i B D → GhPresented Z w R θ B) :
    ∃ E,GhPresented Z w R θ E ∧
      ∀ c,M.mem c E ↔ M.mem c R ∧ ∃ i B,M.mem i w ∧ Rd_entry_d i B D ∧ M.mem c B := by
  obtainₛ X,xr := ⟪w ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,c ∈ X | i ∈ w ∧ c ∈ R ∧ ∃ B ∈ U,rd_entry0_sat_l(i,B,D) ∧ c ∈ B⟫ using J
  have law i c (iw : M.mem i w) (cr : M.mem c R) :
      Rd_entry_d i c W ↔ ∃ B,Rd_entry_d i B D ∧ M.mem c B := by
    constructor
    · intro h
      obtain ⟨_,_,_,_,B,_,iB,cb⟩ := (read i c).mp h
      exact ⟨B,iB,cb⟩
    · rintro ⟨B,iB,cb⟩
      exact (read i c).mpr ⟨(xr i).mpr (.inl iw),(xr c).mpr (.inr cr),iw,cr,B,
       df.output_mem_of_pairMember iB,iB,cb⟩
  obtain ⟨E,union⟩ := gh_index_union Z R W w
  refine ⟨E,gh_countable_union Z real ad dc th W ?_ E union,fun c => (union c).trans ?_⟩
  · intro i iw C cell
    obtain ⟨B,_,iB⟩ := df.2.2 i iw
    have eq : C=B := Z.1.eq_of_same_members _ _ (fun c=>by
      rw [cell c]
      constructor
      · rintro ⟨cr,h⟩
        obtain ⟨B',iB',cb'⟩ := (law i c iw cr).mp h
        exact df.1.2 i B' B iB' iB ▸ cb'
      · intro cb
        have cr := sub i B iB c cb
        exact ⟨cr,(law i c iw cr).mpr ⟨B,iB,cb⟩⟩)
    exact eq ▸ pres i B iB
  · apply and_congr_right
    intro cr
    constructor
    · rintro ⟨i,iw,ic⟩
      obtain ⟨B,iB,cb⟩ := (law i c iw cr).mp ic
      exact ⟨i,B,iw,iB,cb⟩
    · rintro ⟨i,B,iw,iB,cb⟩
      exact ⟨i,iw,(law i c iw cr).mpr ⟨B,iB,cb⟩⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2300000 in
theorem presented_marked_payload_of_local_sets {w R f g x A S U β b θ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (xr : M.mem x R) (lev : Ja_d S β U) (co : M.IsCofinalOrdinalSequence J b w β)
    (ad : AD_d J) (th : Theta J R θ)
    (earlier : ∀ B,M.mem B U → M.MemberSubset B R → GhPresented Z w R θ B) :
    ∃ E, GhPresented Z w R θ E ∧ M.MemberSubset E R ∧ GhNativeDecoderData w R f g x E decode := by
  obtain ⟨bf,bc⟩ := cofinal_function Z co
  obtain ⟨e,Q,F₀,H,T,L,ew,qf,zero,mark,typed,hread,tt,iso,fix,sready,root'⟩ :=
    realized_moving Z real idx dc ar seed sU ready root xr lev bf bc
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev ut sU ready
  have wb := gh_native_ready_above_omega Z real seed lev ut sU ready
  have wU := ((ord w).mp wb).1
  have cross := limit_cross_values_of_native Z lim.1 ut sU (fun i h=>((ord i).mp h).1) ready.2.1
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  obtain ⟨D,df,dsub,blocks⟩ := block_sequence Z real idx lim seed.transitive lev rU wb wU cross ew qf
  obtain ⟨E,eU,er⟩ := presented_omega_block_union Z real ad dc th df dsub (fun i B iB => earlier B (df.output_mem_of_pairMember iB) (dsub i B iB))
  have sub : M.MemberSubset E R := fun c h=>((er c).mp h).1
  obtain ⟨N,nf,no,anchor,raw⟩ := joined_names Z real idx ew qf zero mark typed hread
  let rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtainₛ P',prel,pr := ⟪a,b ∈ R | ∃ c,GhCodePair(w,f,g,a,b,c) ∧ c ∈ E⟫ using J
  have native a b u v (au : Rd_entry_d a u N) (bv : Rd_entry_d b v N) :
      Rd_entry_d a b P' ↔ M.mem u v := by
    have ar' := nf.input_mem_of_pairMember au
    have br := nf.input_mem_of_pairMember bv
    constructor
    · intro ab
      obtain ⟨_,_,c,cc,ce⟩ := (pr a b).mp ab
      exact (raw a b c u v cc au bv).mp ((blocks c).mp ((er c).mp ce).2).2
    · intro uv
      obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (rf a ar') (rf b br)
      have cr := (real.2 c).mpr (fn0_function_l K cc.1)
      exact (pr a b).mpr ⟨ar',br,c,cc,(er c).mpr ⟨cr,(blocks c).mpr ⟨cr,(raw a b c u v cc au bv).mpr uv⟩⟩⟩
  have cmp := iso.bijection_l K
  obtainₛ F',fn',fr := ⟪L ∘ N⟫ via nf,cmp.1.1
  have fo : M.IsSetSurjectiveOnto J F' R T := by
    intro y yt
    obtain ⟨z,zh,zy⟩ := cmp.2 y yt
    obtain ⟨a,ar',az⟩ := no z zh
    exact ⟨a,ar',(fr a y).mpr ⟨ar',z,az,zy⟩⟩
  have edge a b u v (au : Rd_entry_d a u F') (bv : Rd_entry_d b v F') : Rd_entry_d a b P' ↔ M.mem u v := by
    obtain ⟨_,y,ay,yu⟩ := (fr a u).mp au
    obtain ⟨_,z,bz,zv⟩ := (fr b v).mp bv
    exact (native a b y z ay bz).trans (iso.member _ _ _ _ yu zv)
  have wc : Wc_map_d R P' T F' := by
    refine ⟨tt,fn0_of_function_l K fn',fo,?_⟩
    intro b _ y _ by' x' xt
    constructor
    · intro xy;obtain ⟨a,ar',ax⟩ := fo x' xt;exact ⟨a,ar',(edge a b x' y ax by').mpr xy,ax⟩
    · rintro ⟨a,_,ab,ax⟩;exact (edge a b x' y ax by').mp ab
  have lit : GhLiteralAnchors (M:=M) w R f g F' := by
    intro y a yr ya
    have ay := anchor y a yr ya
    exact (fr a y).mpr ⟨nf.input_mem_of_pairMember ay,y,ay,fix y yr⟩
  exact ⟨E,eU,sub,P',T,F',A,S,wc,pr,edge,lit,ar,seed,sready,root'⟩

#print axioms rank_in_first_cut
#print axioms presented_omega_block_union
#print axioms presented_marked_payload_of_local_sets
end UltimateL.RouteA
