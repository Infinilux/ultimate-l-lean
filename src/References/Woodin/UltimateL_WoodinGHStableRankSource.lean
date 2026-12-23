import UltimateL_WoodinGHLocalCutRead
import UltimateL_WoodinGHReflectingRanks

/-! The parameter for the KKMW relative stable ordinal.  Above each
requested bound construct an actual binary comparison coded by ONE set of
reals B.  L(B,R) recovers precisely the original rank graph, although the
original surjection was chosen in the ambient universe.  No choice of
members of the rank classes and no determinacy are needed here.  This is
the rank source, not the strong partition theorem for the stable ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R η F B : M.Domain} (real : Baire_d J w R)

private def EncodesRank (w R F B : M.Domain) : Prop :=
  ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
    ∀ i j, Rd_entry_d x i F → Rd_entry_d y j F → (M.mem p B ↔ M.mem i j)

include real in
private theorem mkRankCode (fn : M.IsSetFunctionFromTo J F R η) :
    ∃ B, M.MemberSubset B R ∧ EncodesRank Z w R F B := by
  obtainₛ C,read := ⟪p ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,p,x,y) ∧
    ∃ i ∈ η, ∃ j ∈ η, rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(y,j,F) ∧ i∈j⟫
  refine ⟨C,fun _ h => ((read _).mp h).1,?_⟩
  intro p pr x xr y yr sp i j xi yj
  constructor
  · intro pc
    obtain ⟨_,u,_,v,_,sp',a,_,b,_,ua,vb,ab⟩ := (read p).mp pc
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
    exact fn.1.2 x a i ua xi ▸ fn.1.2 y b j vb yj ▸ ab
  · intro ij
    exact (read p).mpr ⟨pr,x,xr,y,yr,sp,i,fn.output_mem_of_pairMember xi,
      j,fn.output_mem_of_pairMember yj,xi,yj,ij⟩

include real in
set_option maxHeartbeats 1600000 in
private theorem exactRankInSeed {S : M.Domain}
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (sub : M.MemberSubset B R) (code : EncodesRank Z w R F B) (seed : Seed (M:=M) B R S) :
    ∃ C, La_d S C ∧ La_d S F ∧ Wc_map_d R C η F ∧
      ∀ x y, Rd_entry_d x y C ↔ M.mem x R ∧ M.mem y R ∧ ∃ p, M.mem p B ∧ GhSplit Z w p x y := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let r := seed.real Z
  let b : L.Domain := ⟨B,seed.contains_left Z⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K rv.1).eq_l Z.1 real.1).symm
  obtain ⟨C,edge⟩ := gh_lift_tagged_relation Z k e (w:=v) (R:=r) (Y:=b) real sub
  have reads {x y i j : M.Domain} (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j F) :
      Rd_entry_d x y (e.map C) ↔ M.mem i j := by
    have xr := fn.input_mem_of_pairMember xi
    have yr := fn.input_mem_of_pairMember yj
    constructor
    · intro xy
      obtain ⟨_,_,p,pb,sp⟩ := (edge x y).mp xy
      exact (code p (sub _ pb) x xr y yr sp i j xi yj).mp pb
    · intro ij
      obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr
      exact (edge x y).mpr ⟨xr,yr,p,(code p pr x xr y yr sp i j xi yj).mpr ij,sp⟩
  have collapse : Wc_map_d R (e.map C) η F := by
    refine ⟨ord.transitive,fn0_of_function_l K fn,onto,?_⟩
    intro a _ i _ ai j jη
    constructor
    · intro ji
      obtain ⟨y,yr,yj⟩ := onto j jη
      exact ⟨y,yr,(reads yj ai).mpr ji,yj⟩
    · rintro ⟨y,_,ya,yj⟩
      exact (reads yj ai).mp ya
  have hWf : Wf_rel_d (e.map r) (e.map C) := collapse.well_founded_l K
  obtain ⟨A,G,native⟩ := wc_map_exists_l W (image_wf_reflect_l e.map e.full hWf)
  have eq : e.map G = F := Wc_map_d.graph_unique_l Z (wc_image_l W.1 Z.1 e.map e.inj e.full native) collapse
  exact ⟨e.map C,C.property,eq ▸ G.property,collapse,edge⟩

include real in
/-- Construct the full-real seed and the exact rank source for a KKMW
candidate above any single prescribed bound.  The bounded collapse
matrix has unique ordinal and graph, already in L(B,R). -/
theorem gh_stable_rank_source {θ ν : M.Domain} (th : Theta J R θ) (small : M.mem ν θ) :
    ∃ η F B S C, M.mem ν η ∧ M.mem η θ ∧ M.IsOrdinal η ∧ M.MemberSubset B R ∧
      Seed (M:=M) B R S ∧ La_d S C ∧ La_d S F ∧
      M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
      Wc_map_d R C η F ∧
      (∀ x y, Rd_entry_d x y C ↔ M.mem x R ∧ M.mem y R ∧ ∃ p, M.mem p B ∧ GhSplit Z w p x y) ∧
      ∀ U G, Wc_map_d R C U G → U = η ∧ G = F := by
  obtain ⟨η,ηθ,νη⟩ := (gh_theta_limit Z real th).2.2 ν small
  obtain ⟨F,fn,onto⟩ : ∃ F, M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η :=
    Classical.byContradiction fun no => th.2.2 η ηθ ⟨⟨ν,νη⟩,no⟩
  obtain ⟨B,sub,code⟩ := mkRankCode Z real fn
  obtain ⟨S,seed⟩ := seed_exists Z B R
  obtain ⟨C,oldC,oldF,collapse,edges⟩ := exactRankInSeed Z real (th.1.mem ηθ) fn onto sub code seed
  exact ⟨η,F,B,S,C,νη,ηθ,th.1.mem ηθ,sub,seed,oldC,oldF,fn,onto,collapse,edges,
    fun _ _ valid => ⟨valid.unique_l Z collapse,valid.graph_unique_l Z collapse⟩⟩

/-- All universal tests in the rank certificate are bounded.  The two
clocks are genuine reals; the relation graph itself is existential. -/
set_predicate GhStableRankCheck / ghStableRankCheck_m (w R B l h C U G) in M using Z.1 :=
  ⟪(∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,C) ↔ GhCutTagged(w,l,h,B,x,y)) ∧
    wc_map_sat_l(R,C,U,G)⟫

theorem ghStableRankCheck_delta {n} (w R B l h C U G : Term n) :
    (ghStableRankCheck_m w R B l h C U G).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (ghCutTagged_delta ..))))
    (wc_map_delta_l ..)

set_predicate GhStableRankExists / ghStableRankExists_m (w R B l h) in M using Z.1 :=
  ⟪∃ C U G, GhStableRankCheck(w,R,B,l,h,C,U,G)⟫

theorem ghStableRankExists_sigma {n} (w R B l h : Term n) :
    (ghStableRankExists_m w R B l h).IsSigma1 :=
  .existsE (.existsE (.existsE (.lift (.base (ghStableRankCheck_delta ..)))))

private theorem changeRelation {A C D U G : M.Domain} (h : Wc_map_d A C U G)
    (same : ∀ x, M.mem x A → ∀ y, M.mem y A → (Rd_entry_d x y C ↔ Rd_entry_d x y D)) :
    Wc_map_d A D U G := by
  refine ⟨h.transitive,h.function,h.onto,?_⟩
  intro a aa i iu ai j ju
  exact (h.equation a aa i iu ai j ju).trans <|
    exists_congr fun b => and_congr_right fun ba => and_congr (same b ba a aa) Iff.rfl

/- For each bound the parameter B yields a *fixed Σ₁ assertion* in
L(B,R) with only B,R,ω and two actual real parameters.  Every witness
in any domain T, even one using a different comparison graph, must
contain the same ordinal η and graph F. There is no old surjection
parameter in the assertion and no promised partition property. -/
include real in
set_option maxHeartbeats 1400000 in
theorem gh_stable_rank_certificate {θ ν : M.Domain} (th : Theta J R θ) (small : M.mem ν θ) :
    ∃ B S l h η F, M.MemberSubset B R ∧ Seed (M:=M) B R S ∧ M.mem l R ∧ M.mem h R ∧
      M.mem ν η ∧ M.mem η θ ∧ M.IsOrdinal η ∧
      (∃ C, La_d S C ∧ La_d S η ∧ La_d S F ∧ GhStableRankCheck w R B l h C η F) ∧
      ∀ T C U G, M.mem C T → M.mem U T → M.mem G T →
        GhStableRankCheck w R B l h C U G → U = η ∧ G = F ∧ M.mem η T ∧ M.mem F T := by
  obtain ⟨η,F,B,S,C,νη,ηθ,ord,sub,seed,oldC,oldF,_fn,_onto,collapse,edge,_⟩ :=
    gh_stable_rank_source Z real th small
  obtain ⟨l,h,cl⟩ := gh_clock_exists Z real.1
  have clock : GhDigits Z w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  have read x (xr : M.mem x R) y (yr : M.mem y R) :
      Rd_entry_d x y C ↔ GhCutTagged w l h B x y := by
    constructor
    · intro xy
      obtain ⟨_,_,p,pb,sp⟩ := (edge x y).mp xy
      exact ⟨p,pb,(gh_fixed_split Z real clock (sub p pb) xr yr).mpr sp⟩
    · rintro ⟨p,pb,sp⟩
      exact (edge x y).mpr ⟨xr,yr,p,pb,(gh_fixed_split Z real clock (sub p pb) xr yr).mp sp⟩
  refine ⟨B,S,l,h,η,F,sub,seed,(real.2 l).mpr clock.1,(real.2 h).mpr clock.2.1,νη,ηθ,ord,
    ⟨C,oldC,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive ord,oldF,read,collapse⟩,?_⟩
  intro T D U G _ ut gt valid
  have actual := changeRelation valid.2 (fun x xr y yr => (valid.1 x xr y yr).trans (read x xr y yr).symm)
  have eq := actual.unique_l Z collapse
  have eg := actual.graph_unique_l Z collapse
  exact ⟨eq,eg,eq ▸ ut,eg ▸ gt⟩

#print axioms ghStableRankExists_sigma
#print axioms gh_stable_rank_certificate

#print axioms gh_stable_rank_source
end UltimateL.Intro.RankMarker
