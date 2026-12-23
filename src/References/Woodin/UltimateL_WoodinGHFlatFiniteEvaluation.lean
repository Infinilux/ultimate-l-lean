import UltimateL_WoodinGHFlatApproximation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G : M.Domain}

/- Directedness of the approximating tables, including at nonstandard
indices. The proof uses the induction principle *in* the model. -/
include real in
theorem gh_flat_directed (lf : M.IsSetFunctionFromTo J L w V)
    (grow : ∀ i j G H, M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j H L →
      GhFlatSub (M:=M) G H) :
    ∀ i j G H, M.mem i w → M.mem j w → Rd_entry_d i G L → Rd_entry_d j H L →
      ∃ k, M.mem k w ∧ ∃ A, Rd_entry_d k A L ∧ GhFlatSub (M:=M) G A ∧ GhFlatSub (M:=M) H A := by
  have pers : ∀ j, M.mem j w → ∀ i, M.mem i j → ∀ G H,
      Rd_entry_d i G L → Rd_entry_d j H L → GhFlatSub (M:=M) G H := by
    apply real.1.induction (fun j => ∀ i, M.mem i j → ∀ G H,
      Rd_entry_d i G L → Rd_entry_d j H L → GhFlatSub (M:=M) G H)
    · obtainₛ B,bb := ⟪j ∈ w | ∀ i ∈ j, ∀ G H, rd_entry0_sat_l(i,G,L) → rd_entry0_sat_l(j,H,L) →
        ∀ p x, rd_entry0_sat_l(p,x,G) → rd_entry0_sat_l(p,x,H)⟫ using J
      exact ⟨B,bb⟩
    · intro e emp i ie; exact (emp _ ie).elim
    · intro k kw ih j sj i ij G H ig jh
      rcases (sj i).mp ij with lt|eq
      · obtain ⟨A,_,ka⟩ := lf.2.2 k kw
        exact fun p x h => grow k j A H sj ka jh p x (ih i lt G A ig ka p x h)
      · obtain rfl := Z.1.eq_of_same_members _ _ eq
        exact grow _ _ _ _ sj ig jh
  intro i j G H iw jw ig jh
  have o := real.1.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (o.mem iw) (o.mem jw) with rfl|ij|ji
  · obtain rfl := lf.1.2 _ _ _ ig jh
    exact ⟨i,iw,G,ig,fun _ _ => id,fun _ _ => id⟩
  · exact ⟨j,jw,H,jh,pers j jw i ij G H ig jh,fun _ _ => id⟩
  · exact ⟨i,iw,G,ig,fun _ _ => id,pers i iw j ji H G jh ig⟩

include real in
set_option maxHeartbeats 2100000 in
theorem gh_flat_evaluation_union (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (lf : M.IsSetFunctionFromTo J L w V)
    (incl : ∀ G, M.mem G V → GhFlatSub (M:=M) G D)
    (step : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j G' L →
        ∀ p x, Rd_entry_d p x G' ↔ Rd_entry_d p x G ∨
          (M.mem p R ∧ M.mem x C ∧ GhFlatStep (M:=M) w R z f g S F B G p x)) :
    ∀ p x, Rd_entry_d p x D ↔ ∃ i, M.mem i w ∧ ∃ G, Rd_entry_d i G L ∧ Rd_entry_d p x G := by
  have dir := gh_flat_directed Z real lf (fun i j G H sj ig jh p x px =>
    (step i j G H sj ig jh p x).mpr (.inl px))
  obtainₛ W,un := ⟪R ∪ C⟫
  obtainₛ Q,_rel,read := ⟪p,x ∈ W | ∃ i ∈ w, ∃ G, rd_entry0_sat_l(i,G,L) ∧ rd_entry0_sat_l(p,x,G)⟫ using J
  have cl : GhFlatClosed (M:=M) w R z f g S F B C Q := by
    intro p pr x xc st
    refine (read _ _).mpr ⟨(un _).mpr (.inl pr),(un _).mpr (.inr xc),?_⟩
    have prev : ∃ i, M.mem i w ∧ ∃ G, Rd_entry_d i G L ∧ GhFlatStep (M:=M) w R z f g S F B G p x := by
      obtain ⟨i,iw,t,tr,tag,body⟩ := st
      rcases body with seed|ord|⟨k,km,kn,a,ar,s,sr,b,br,c,cr,as',bc,u,v,r,au,bv,cv,op⟩
      · obtain ⟨G,_,ig⟩ := lf.2.2 i iw
        exact ⟨i,iw,G,ig,i,iw,t,tr,tag,.inl seed⟩
      · obtain ⟨G,_,ig⟩ := lf.2.2 i iw
        exact ⟨i,iw,G,ig,i,iw,t,tr,tag,.inr (.inl ord)⟩
      · obtain ⟨l,lw,X,lx,hx⟩ := ((read _ _).mp au).2.2
        obtain ⟨m,mw,Y,my,hy⟩ := ((read _ _).mp bv).2.2
        obtain ⟨n,nw,T,nt,ht⟩ := ((read _ _).mp cv).2.2
        obtain ⟨j,jw,A,ja,xa,ya⟩ := dir l m X Y lw mw lx my
        obtain ⟨d,dw,G,dg,ag,tg⟩ := dir j n A T jw nw ja nt
        exact ⟨d,dw,G,dg,i,iw,t,tr,tag,.inr (.inr
          ⟨k,km,kn,a,ar,s,sr,b,br,c,cr,as',bc,u,v,r,ag _ _ (xa _ _ hx),ag _ _ (ya _ _ hy),tg _ _ ht,op⟩)⟩
    obtain ⟨i,iw,G,ig,h⟩ := prev
    obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw
    obtain ⟨A,_,ja⟩ := lf.2.2 j jw
    exact ⟨j,jw,A,ja,(step i j G A sj ig ja p x).mpr (.inr ⟨pr,xc,h⟩)⟩
  exact fun p x => ⟨fun h => ((read _ _).mp (((table p x).mp h).2.2 Q cl)).2.2,
    fun ⟨_,_,G,ig,px⟩ => incl G (lf.output_mem_of_pairMember ig) _ _ px⟩

include real ad dc th idx in
set_option maxHeartbeats 2100000 in
theorem gh_flat_local_match_of_match (ez : ∀ v, ¬ M.mem v z)
    (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (chart : GhNativeAt Z w R θ f g U H) (uc : M.MemberSubset U C)
    (base : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H))
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U) :
    GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H) := by
  obtain ⟨V,L,lf,vo,step⟩ := gh_flat_approximants_of_match Z real ad dc th idx ez table chart uc @base @leaf sub
  have val := gh_flat_evaluation_union Z real table lf (fun G gv => (vo G gv).1) step
  intro p q pn qn
  obtain ⟨P,_,pl⟩ := pn.1
  obtain ⟨Q,_,ql⟩ := qn.1
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ E,_rel,read := ⟪i,x∈W | ∃ a b G, rd_entry0_sat_l(x,a,P) ∧ rd_entry0_sat_l(x,b,Q) ∧
    rd_entry0_sat_l(i,G,L) ∧ GhChartMatch(G,H,a,b)⟫ using J
  have law i (iw : M.mem i w) G (ig : Rd_entry_d i G L) x (xf : Fn0_d w w x) :
      Rd_entry_d i x E ↔ GhChartMatch (M:=M) G H (p x) (q x) := by
    refine (read _ _).trans ⟨?_,?_⟩
    · rintro ⟨_,_,a,b,A,xa,xb,ia,hit⟩
      obtain rfl := (pl x xf a).mp xa
      obtain rfl := (ql x xf b).mp xb
      obtain rfl := lf.1.2 _ _ _ ia ig
      exact hit
    · intro hit
      exact ⟨(un _).mpr (.inl iw),(un _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))),
        p x,q x,G,(pl x xf _).mpr rfl,(ql x xf _).mpr rfl,ig,hit⟩
  have each i (iw : M.mem i w) : GhPointclass Z w R θ (fun x => Rd_entry_d i x E) := by
    obtain ⟨G,gv,ig⟩ := lf.2.2 i iw
    apply gh_pc_congr Z (gh_flat_unpack Z real ad dc th (vo G gv).2 pn qn)
    exact fun x xf => (law i iw G ig x xf).symm
  apply gh_pc_congr Z (gh_pc_union Z real (gh_countable_union Z real ad dc th) each)
  intro x xf
  constructor
  · rintro ⟨i,iw,ix⟩
    obtain ⟨G,_,ig⟩ := lf.2.2 i iw
    obtain ⟨y,py,qy⟩ := (law i iw G ig x xf).mp ix
    exact ⟨y,(val _ _).mpr ⟨i,iw,G,ig,py⟩,qy⟩
  · rintro ⟨y,py,qy⟩
    obtain ⟨i,iw,G,ig,h⟩ := (val _ _).mp py
    exact ⟨i,iw,(law i iw G ig x xf).mpr ⟨y,h,qy⟩⟩

include real ad dc th idx in
set_option maxHeartbeats 2100000 in
theorem gh_flat_local_match (ez : ∀ v, ¬ M.mem v z)
    (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (chart : GhNativeAt Z w R θ f g U H) (uc : M.MemberSubset U C)
    (base : GhStageLift Z w R θ f g F H)
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U) :
    GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H) := by
  intro p q pn qn
  have b : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H) := by
    intro a t na nt; exact gh_stage_chart_match Z real ad dc th chart base na nt
  exact gh_flat_local_match_of_match Z real ad dc th idx ez table chart uc @b @leaf sub pn qn

#print axioms gh_flat_directed
#print axioms gh_flat_evaluation_union
#print axioms gh_flat_local_match
end UltimateL.Intro.RankMarker
