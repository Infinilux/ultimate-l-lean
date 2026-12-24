import UltimateL_WoodinGHNormAssignmentShelf

/-! A genuine fragment shelf rules out every new assignment when the
rank has successor height above omega, not only the successor of a
limit. In the high case native digits compress a whole sequence into a
single member of the *same* rank. The surrounding transitive copy is
not required to be rudimentarily closed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2000000

include Z in
private theorem from_shelf {P D F : M.Domain} {pred : M.Domain→Prop}
    (T) (tt : M.TransitiveSet T) (dt : M.mem D T) (fp : M.MemberSubset F P)
    (shelf : ∃ h, M.mem h D ∧ M.MemberSubset h P ∧ ∀ p,M.mem p P → (M.mem p h ↔ pred p))
    (correct : ∀p,M.mem p F ↔ pred p) : M.mem F T := by
  obtain ⟨h,hd,sub,row⟩ := shelf
  have eq : h = F := Z.1.eq_of_same_members _ _ fun p=>
    ⟨fun ph=>(correct p).mpr ((row p (sub p ph)).mp ph),fun pf=>(row p (fp p pf)).mpr ((correct p).mp pf)⟩
  exact eq ▸ tt D dt h hd

theorem gh_norm_successor_assignment_recover {T V W w X f g o d P L D a b F : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)
    (tv : M.TransitiveSet V) (step : Jh_step_d V W) (tt : M.TransitiveSet T) (tw : M.MemberSubset T W)
    (wu : M.mem w W) (xt : M.mem X T) (fu : M.mem f W) (gu : M.mem g W)
    (pt : M.mem P T) (lt : M.mem L T) (dt : M.mem D T)
    (shelf : GhNormAssignmentShelf (M:=M) w X f g o d P L D)
    (rank : Vr_d W a X) (suc : M.SuccessorOf a b) (wa : M.mem w a)
    (fw : M.mem F W) (fn : M.IsSetFunctionFromTo J F w X) : M.mem F T := by
  obtain ⟨every,bound,ls,ds⟩ := shelf
  have prod : M.IsCartesianProduct J P w X := by
    intro p; refine ⟨fun h=>bound p h,?_⟩
    rintro ⟨i,iw,y,yx,pair⟩
    obtain ⟨r,rp,pc⟩ := every i iw y yx
    exact kpair_unique_l M Z.1 pc pair ▸ rp
  have fp : M.MemberSubset F P := by
    intro p pf
    obtain ⟨i,y,xy⟩ := fn.1.1 p pf
    have iy : Rd_entry_d i y F := ⟨p,xy,pf⟩
    exact (prod p).mpr ⟨i,fn.input_mem_of_pairMember iy,y,fn.output_mem_of_pairMember iy,xy⟩
  have tr := jh_step_transitive_l K₁ tv step
  have rud := (jh_step_spec_l K₁ step).1
  have xu := tw X xt
  have tx := rank.transitive_l tr xu
  rcases (suc w).mp wa with wb|same
  · obtain ⟨B,bx,rb,cut⟩ := gh_pack_previous Z tr rud xu rank suc
    have bu := tr X xu B bx
    have sub y (yx : M.mem y X) := (cut y (tr X xu y yx)).mp yx
    have wx := tx B bx w (rb.ordinal_subset_l Z tr bu w wb)
    have tags i (iw : M.mem i w) v (vb : M.mem v B) :
        ∃ t, M.mem t B ∧ GhPackTag (M:=M) w X f g o d i v t := by
      let ψ : Delta0UnarySchema 7 := {
        code := closedₛ ghPackDigit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
        delta0 := deltaₛ gh_pack_digit_delta .. }
      let ρ : Env M 7 := ⟨fun j=>[w,f,g,o,d,i,v].get j,fun _=>w⟩
      obtain ⟨t,tu,raw⟩ := gh_norm_successor_separation Z tv step xu ψ ρ
        (Fin.cases wu (Fin.cases fu (Fin.cases gu (Fin.cases (tr w wu o ow) (Fin.cases (tr w wu d dw)
          (Fin.cases (tr w wu i iw) (Fin.cases (tr B bu v vb) (fun j=>j.elim0))))))))
      have eq k : M.mem k t ↔ M.mem k X ∧ GhPackDigit (M:=M) w f g o d i v k := by
        rw [raw];simp only [ψ,schema_eval,ghPackDigit_sat_l Z.1];rfl
      exact ⟨t,gh_pack_rank Z tr rud bu rb wb vb tu (fun k kt=>((eq k).mp kt).2.imp And.right And.left),
        fun k kx=>(eq k).trans (and_iff_right kx)⟩
    let ψ : Delta0UnarySchema 7 := {
      code := closedₛ ghPackStore_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
      delta0 := deltaₛ gh_pack_store_delta .. }
    let ρ : Env M 7 := ⟨fun j=>[w,X,f,g,o,d,F].get j,fun _=>w⟩
    obtain ⟨k,kw,raw⟩ := gh_norm_successor_separation Z tv step bu ψ ρ
       (Fin.cases wu (Fin.cases xu (Fin.cases fu (Fin.cases gu (Fin.cases (tr w wu o ow)
       (Fin.cases (tr w wu d dw) (Fin.cases fw (fun j=>j.elim0))))))))
    have code v : M.mem v k ↔ M.mem v B ∧ GhPackStore (M:=M) w X f g o d F v := by
      rw [raw];simp only [ψ,schema_eval,ghPackStore_sat_l Z.1];rfl
    have kx := (cut k kw).mpr (fun v vk=>((code v).mp vk).1)
    apply from_shelf Z T tt dt fp (ds k kx)
    intro p; apply gh_pack_value Z tx fn _ p
    intro i y v iy vx
    exact gh_pack_value_row Z hw idx (tx w wx) ow dw ne tx fn tags sub code iy vx
  · have eq := Z.1.eq_of_same_members w b same
    subst b
    let ψ : Delta0UnarySchema 3 := {
      code := closedₛ ghPackEntry_m (.bound 1) (.bound 2) (.bound 3) .newest
      delta0 := deltaₛ gh_pack_entry_delta .. }
    let ρ : Env M 3 := ⟨fun j=>[w,X,F].get j,fun _=>w⟩
    obtain ⟨k,kw,raw⟩ := gh_norm_successor_separation Z tv step (tw _ pt) ψ ρ
      (Fin.cases wu (Fin.cases xu (Fin.cases fw (fun j=>j.elim0))))
    have code p : M.mem p k ↔ GhPackEntry (M:=M) w X F p := by
      have eq' : M.mem p k ↔ M.mem p P ∧ GhPackEntry (M:=M) w X F p := by
        rw [raw];simp only [ψ,schema_eval,ghPackEntry_sat_l Z.1];rfl
      refine eq'.trans ⟨And.right,fun val=>⟨?_,val⟩⟩
      obtain ⟨i,iw,v,vx,pc,_⟩ := val
      exact (prod p).mpr ⟨i,iw,v,vx,pc⟩
    have kx := gh_pack_limit_code Z tr rud xu rank suc (hw.isLimitOrdinal K) (fun _=>id) kw code
    exact from_shelf Z T tt lt fp (ls k kx) (gh_pack_read Z fn code tx)

#print axioms gh_norm_successor_assignment_recover
end UltimateL.Intro.RankMarker
