import UltimateL_WoodinWadgeAD
import UltimateL_WoodinGHExactClock
import UltimateL_SteelCofinalBuild

/-! Each strict Wadge step, with internal determinacy explicitly
assumed, gives both a positive and a negative one-step-delay response.
The time index is the actual model's ordinal ω; the proof tracks the
even/odd full-play prefix instead of using a vague continuity bound. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem gh_first_follows_prefix {w T σ a b n : M.Domain}
    (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo I σ T w) (fa : M.IsSetFunctionFromTo I a w w)
    (fb : M.IsSetFunctionFromTo I b w w)
    (ha : Gm_follows_d I true w σ a) (hb : Gm_follows_d I true w σ b)
    (nw : M.mem n w)
    (opp : ∀ i, M.mem i n → Gm_turn_d I false w i → MatchAt (M:=M) i a b) :
    ∀ i, M.mem i n → MatchAt (M:=M) i a b := by
  intro i ni c ia
  apply Classical.byContradiction
  intro miss
  obtainₛ Bad,read := ⟪j ∈ n | ∃ d, rd_entry0_sat_l(j,d,a) ∧ ¬ rd_entry0_sat_l(j,d,b)⟫
  obtain ⟨j,hj,min⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨ni,c,ia,miss⟩⟩
  obtain ⟨jn,d,jd,ne⟩ := (read j).mp hj
  have jw := (hw.isOrdinal K).transitive n nw j jn
  have agree k (kj : M.mem k j) e (ke : Rd_entry_d (M:=M) k e a) : Rd_entry_d (M:=M) k e b := by
    apply Classical.byContradiction
    intro no
    exact min k ((read k).mpr ⟨(hw.members_areOrdinals K n nw).transitive j jn k kj,e,ke,no⟩) kj
  by_cases turn : Gm_turn_d I true w j
  · obtain ⟨s,_,sa,_⟩ := ds_prefix_l I Z hw fa jw
    have sb := transfer_cut Z hw jw fa fb sa agree
    obtain ⟨e,_,je⟩ := fb.2.2 j jw
    have eq := fn.1.2 s d e (ha j jw turn s sa d jd) (hb j jw turn s sb e je)
    exact ne (eq.symm ▸ je)
  · exact ne (opp j jn turn d jd)

set_predicate GhOneDelay / ghOneDelay_m (w R f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,R,R) ∧
    ∀ p ∈ w, ∀ q ∈ w, Formula.satisfies_isSuccessor_iff(q,p) →
      ∀ x ∈ R, ∀ x' ∈ R, ∀ y ∈ R, ∀ y' ∈ R, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x',y',f) →
        Initial(p,x,x') → Initial(q,y,y')⟫

theorem gh_first_response_one_delay {w R T L H σ : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w T) (clock : GhExactClock Z w L H)
    (fn : M.IsSetFunctionFromTo I σ T w) :
    ∃ f, Map (M:=M) w R f ∧ GhOneDelay Z w R f ∧
      ∀ y x, Rd_entry_d (M := M) y x f →
        ∃ r, M.mem r R ∧ Re_d I H r y ∧ Re_d I L r x ∧ Gm_follows_d I true w σ r := by
  have t := clock.turns
  have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I false w j) :
      ∃ i, Rd_entry_d (M:=M) i j H := by
    obtain ⟨i,_,ij|ij⟩ := t.cover j jw
    · exact (turn (t.even i j ij)).elim
    · exact ⟨i,ij⟩
  have start (y : M.Domain) (yr : M.mem y R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I H r y := by
    obtain ⟨r,fr,_,ry⟩ := t.join ((real.2 y).mp yr) ((real.2 y).mp yr)
    exact ⟨r,fr,ry⟩
  obtain ⟨f,map,read⟩ := winning_response_map Z true real finite t.right.1 t.left.1
    (fun i j hij => .inr (t.lowH i j hij)) t.odd cover fn start
  refine ⟨f,map,⟨fn0_function_l K map.1,?_⟩,fun y x yx => ((read y x).mp yx).2.2⟩
  intro p pw q _ qp y _ y' _ x _ x' _ yx yx' near
  obtain ⟨n,nw,pn⟩ := t.left.1.2.2 p pw
  obtain ⟨m,mn,mw⟩ := real.1.1.2 n nw
  obtain ⟨r,rr,ry,rx,hr⟩ := ((read y x).mp yx).2.2
  obtain ⟨r',rr',ry',rx',hr'⟩ := ((read y' x').mp yx').2.2
  have agree := gh_first_follows_prefix Z real.1 fn ((real.2 r).mp rr) ((real.2 r').mp rr') hr hr' mw (by
    intro j jm turn a ja
    obtain ⟨i,ij⟩ := cover j ((real.1.isOrdinal K).transitive m mw j jm) turn
    have ip := clock.right_prefix Z mn pn ij jm
    obtain ⟨l,il,la⟩ := (ry'.2 i a).mp (near i ip a ((ry.2 i a).mpr ⟨j,ij,ja⟩))
    exact t.right.1.1.2 i l j il ij ▸ la)
  intro i iq a ia
  obtain ⟨j,ij,ja⟩ := (rx.2 i a).mp ia
  exact (rx'.2 i a).mpr ⟨j,ij,agree j (clock.left_prefix Z qp mn pn ij iq) a ja⟩

/-- Both signed delayed reductions from the smaller set to the larger
are available under the explicit ordinary AD hypothesis. -/
theorem gh_signed_delayed_of_wadge_step {w R A B : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (strict : WadgeStrict w R B A) (sign : Prop) :
    ∃ f, GhOneDelay Z w R f ∧
      ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d (M := M) x y f →
        (sign ↔ (M.mem x B ↔ M.mem y A)) := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  let t := clock.turns
  have payExists : ∃ P, ∀ r, M.mem r P ↔ M.mem r R ∧
      ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ Re_d I L r x ∧ Re_d I H r y ∧
        (sign ↔ (M.mem x A ↔ M.mem y B)) := by
    by_cases sign' : sign
    · obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
        Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ (x ∈ A ↔ y ∈ B)⟫ using I
      exact ⟨P,fun r => (pay r).trans (and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => iff_of_true sign' h,fun h => h.mp sign'⟩)⟩
    · obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
        Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ ¬(x ∈ A ↔ y ∈ B)⟫ using I
      exact ⟨P,fun r => (pay r).trans (and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => iff_of_false sign' h,fun h good => sign' (h.mpr good)⟩)⟩
  obtain ⟨P,pay⟩ := payExists
  rcases (ad_iff_l I Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,_,slow,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine ⟨f,slow,fun y _ x _ yx => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    exact (re_unique_l I Z.1 rx' rx) ▸ (re_unique_l I Z.1 ry' ry) ▸ law.trans Iff.comm
  · have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I true w j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    have loses x (xr : M.mem x R) y (yr : M.mem y R) (xy : Rd_entry_d (M := M) x y f) :
        ¬ (sign ↔ (M.mem x A ↔ M.mem y B)) := by
      obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2
      exact fun law => win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,law⟩)
    by_cases positive : sign
    · have flip : FlipReduces (M := M) w R A B := by
        refine ⟨f,map,fun x xr y yr xy => ?_⟩
        have opp := fun h => loses x xr y yr xy (iff_of_true positive h)
        exact ⟨fun h k => opp (iff_of_true h k),
          fun h => Classical.byContradiction (fun no => opp (iff_of_false no h))⟩
      exact (strict.2 (flip_trans_flip Z real flip (reduces_trans_flip Z real strict.1 flip))).elim
    · have red : Reduces (M := M) w R A B := by
        refine ⟨f,map,fun x xr y yr xy => Classical.byContradiction (fun bad => ?_)⟩
        exact loses x xr y yr xy (iff_of_false positive bad)
      exact (strict.2 red).elim

#print axioms gh_first_response_one_delay
#print axioms gh_signed_delayed_of_wadge_step
end UltimateL.Intro.WeakCollapse
