import UltimateL_WoodinSteelRankedCut
import UltimateL_Intro_GameClosed

/-! The ordinary internal AD strategies give actual continuous Wadge
maps. The winning-response graph is selected by internal Separation.
Continuity uses the model's least disputed finite position, so no
external standardness of its natural numbers is needed. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section Prefix
variable {w T σ a b n : M.Domain}
private theorem follow_agrees_on_prefix (player : Bool) (hw : M.IsOmega w)
    (fn : M.IsSetFunctionFromTo I σ T w) (fa : M.IsSetFunctionFromTo I a w w)
    (fb : M.IsSetFunctionFromTo I b w w)
    (ha : Gm_follows_d I player w σ a) (hb : Gm_follows_d I player w σ b)
    (nw : M.mem n w)
    (opp : ∀ i, M.mem i n → Gm_turn_d I (!player) w i → MatchAt (M:=M) i a b) :
    ∀ i, M.mem i n → MatchAt (M:=M) i a b := by
  let hZF := Z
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
  by_cases turn : Gm_turn_d I player w j
  · obtain ⟨s,_,sa,_⟩ := ds_prefix_l I Z hw fa jw
    have sb := transfer_cut Z hw jw fa fb sa agree
    obtain ⟨e,_,je⟩ := fb.2.2 j jw
    have eq := fn.1.2 s d e (ha j jw turn s sa d jd) (hb j jw turn s sb e je)
    exact ne (eq.symm ▸ je)
  · have other : Gm_turn_d I (!player) w j := by
      cases player with
      | false => exact Classical.byContradiction turn
      | true => exact turn
    exact ne (opp j jn other d jd)
end Prefix

section Response
variable {w R T F G σ : M.Domain} (player : Bool)
set_predicate Response / response_m (w R F G σ x y) in M using I,Z.1 :=
  ⟪∃ r ∈ R, Re_d(F,r,x) ∧ Re_d(G,r,y) ∧ Gm_follows_d[player] (w,σ,r)⟫

variable (real : Baire_d I w R) (finite : Fseq_space_d I w w T)
variable (source : M.IsSetFunctionFromTo I F w w) (target : M.IsSetFunctionFromTo I G w w)
variable (low : ∀ i j, Rd_entry_d (M:=M) i j F → i = j ∨ M.mem i j)
variable (oppTurn : ∀ i j, Rd_entry_d (M:=M) i j F → Gm_turn_d I (!player) w j)
variable (cover : ∀ j, M.mem j w → Gm_turn_d I (!player) w j →
  ∃ i, Rd_entry_d (M:=M) i j F)
variable (strategy : M.IsSetFunctionFromTo I σ T w)
variable (start : ∀ x, M.mem x R → ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I F r x)

include real source low cover strategy in
private theorem responses_agree {x x' y y' n : M.Domain}
    (nw : M.mem n w)
    (left : Response Z player w R F G σ x y)
    (right : Response Z player w R F G σ x' y')
    (near : Initial (M:=M) n x x') :
    ∃ r r', Re_d I G r y ∧ Re_d I G r' y' ∧ ∀ i, M.mem i n → MatchAt (M:=M) i r r' := by
  obtain ⟨r,hr,rx,ry,follow⟩ := left
  obtain ⟨r',hr',rx',ry',follow'⟩ := right
  refine ⟨r,r',ry,ry',follow_agrees_on_prefix Z player real.1 strategy
    ((real.2 r).mp hr) ((real.2 r').mp hr') follow follow' nw ?_⟩
  intro j jn turn a ja
  obtain ⟨i,ij⟩ := cover j ((real.1.isOrdinal K).transitive n nw j jn) turn
  have ii := (low i j ij).elim (fun eq => eq.symm ▸ jn)
    (fun lt => (real.1.members_areOrdinals K n nw).transitive j jn i lt)
  obtain ⟨k,ik,ka⟩ := (rx'.2 i a).mp (near i ii a ((rx.2 i a).mpr ⟨j,ij,ja⟩))
  exact (source.1.2 i k j ik ij) ▸ ka

include real finite source target low oppTurn cover strategy start in
theorem winning_response_map :
    ∃ h, Map (M:=M) w R h ∧
      ∀ x y, Rd_entry_d (M:=M) x y h ↔ M.mem x R ∧ M.mem y R ∧ Response Z player w R F G σ x y := by
  let hZF := Z
  obtainₛ h,hf,read := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ Response[player] (w,R,F,G,σ,x,y)⟫ using I
  case total =>
    intro x hx
    obtain ⟨q,fq,qx⟩ := start x hx
    obtain ⟨r,fr,follow,acts⟩ := battle Z player real.1 finite strategy fq
    have rx := restrict_by (Z:=Z) source fr ((real.2 x).mp hx) (fun i j a ij ia => by
      obtain ⟨k,ik,ka⟩ := (qx.2 i a).mp ia
      obtain rfl := source.1.2 i j k ij ik
      exact acts j (source.output_mem_of_pairMember ij) (oppTurn i j ij) a ka)
    obtain ⟨y,fy,ry⟩ := re_exists_l I Z target fr
    have yr := (real.2 y).mpr fy
    exact ⟨y,yr,r,(real.2 r).mpr fr,rx,ry,follow⟩
  case unique =>
    rintro x _ y y' ⟨yr,hy⟩ ⟨yr',hy'⟩
    have fy := (real.2 y).mp yr
    have fy' := (real.2 y').mp yr'
    refine Fn0_d.ext_l Z.1 (fn0_of_function_l K fy) (fn0_of_function_l K fy') ?_
    intro i iw
    obtain ⟨j,jw,ij⟩ := target.2.2 i iw
    obtain ⟨n,jn,nw⟩ := real.1.1.2 j jw
    obtain ⟨r,r',ry,ry',agree⟩ := responses_agree Z player real source low cover strategy nw hy hy'
      (fun _ _ _ h => h)
    obtain ⟨a,_,ia⟩ := fy.2.2 i iw
    obtain ⟨k,ik,ka⟩ := (ry.2 i a).mp ia
    exact ⟨a,ia,(ry'.2 i a).mpr ⟨j,ij,agree j jn.predecessor_mem a ((target.1.2 i k j ik ij) ▸ ka)⟩⟩
  refine ⟨h,⟨fn0_of_function_l K hf,?_⟩,read⟩
  intro x hx y hy xy i iw
  obtain ⟨j,jw,ij⟩ := target.2.2 i iw
  obtain ⟨n,jn,nw⟩ := real.1.1.2 j jw
  refine ⟨n,nw,?_⟩
  intro x' hx' y' hy' xy' near a ia
  obtain ⟨r,r',ry,ry',agree⟩ :=
    responses_agree Z player real source low cover strategy nw ((read x y).mp xy).2.2 ((read x' y').mp xy').2.2 near
  obtain ⟨k,ik,ka⟩ := (ry.2 i a).mp ia
  exact (ry'.2 i a).mpr ⟨j,ij,agree j jn.predecessor_mem a ((target.1.2 i k j ik ij) ▸ ka)⟩
end Response

/-- Internal AD yields the exact unary semilinearity used by Steel's
classification, for the native continuous reduction graph. This
uses the two-player payoff directly: a first-player win reduces B to
A, and a second-player win reduces the complement of A to B. -/
theorem unary_wadge_semilinearity_of_ad {w R : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) : UnaryWadgeSemilinearity w R := by
  let hZF := Z
  intro A B C _ _ ac
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨L,H,t⟩ := turns_exist Z real.1
  obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
    Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ (x ∈ A ↔ y ∈ B)⟫ using I
  rcases (ad_iff_l I Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I false w j) :
        ∃ i, Rd_entry_d (M:=M) i j H := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact (turn (t.even i j ij)).elim
      · exact ⟨i,ij⟩
    have start (y : M.Domain) (yr : M.mem y R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I H r y := by
      obtain ⟨r,fr,_,ry⟩ := t.join ((real.2 y).mp yr) ((real.2 y).mp yr)
      exact ⟨r,fr,ry⟩
    obtain ⟨h,map,read⟩ := winning_response_map Z true real finite t.right.1 t.left.1
      (fun i j hij => .inr (t.lowH i j hij)) t.odd cover fn start
    refine .inl ⟨h,map,fun y _ x _ yx => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := ((read y x).mp yx).2.2
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    have ex := re_unique_l I Z.1 rx' rx
    have ey := re_unique_l I Z.1 ry' ry
    exact ex ▸ ey ▸ law.symm
  · have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I true w j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨h,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    refine .inr ⟨h,map,fun x xr y yr xy => ?_⟩
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2
    have lose : ¬ (M.mem x A ↔ M.mem y B) :=
      fun law => win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,law⟩)
    exact ((ac x).trans (and_iff_right xr)).trans
      ⟨fun na => Classical.byContradiction (fun nb => lose ⟨fun h => (na h).elim,fun h => (nb h).elim⟩),
        fun yb xa => lose ⟨fun _ => yb,fun _ => xa⟩⟩

theorem unary_wadge_semilinearity_of_ad_sentence {w R : M.Domain}
    (real : Baire_d I w R) (ad : M.SatisfiesSentence Axioms.ad_axiom) :
    UnaryWadgeSemilinearity w R :=
  unary_wadge_semilinearity_of_ad Z real ((ad_axiom_sat_l K).mp ad)

#print axioms winning_response_map
#print axioms unary_wadge_semilinearity_of_ad
#print axioms unary_wadge_semilinearity_of_ad_sentence
end UltimateL.Intro.WeakCollapse

