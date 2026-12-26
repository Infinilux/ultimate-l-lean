import UBPointedPosetAbsolute
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2000000

set_predicate VpTreeVote / vpTreeVote_m (R F T n v) in M :=
  ⟪∀ x ∈ R,branch_sat_l(F,T,x) → rd_entry0_sat_l(n,v,x)⟫

/-- The transferred positive-generic real is read directly from the
original tree filter by a ground, same-real branch test. -/
theorem vp_generic_tree_vote (e : FullMap M E)
    {w R F P Q k : M.Domain} {G H r : E.Domain}
    (kf : M.IsSetFunctionFromTo J k Q P)
    (gsub : E.MemberSubset G (e.map Q))
    (bodies : ∀ t b,Rd_entry_d t b k → VpBody (M:=M) R F t b)
    (hg : ∀ p,E.mem (e.map p) H ↔ M.mem p P ∧ ∃ t b,E.mem (e.map t) G ∧ Rd_entry_d t b k ∧ M.MemberSubset b p)
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x) :
    ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ t,E.mem (e.map t) G ∧ VpTreeVote (M:=M) R F t n v := by
  intro n v
  refine (read n v).trans (and_congr_right fun _=>⟨?_,?_⟩)
  · rintro ⟨p,ph,pv⟩
    obtain ⟨_,t,b,tg,tb,bp⟩ := (hg p).mp ph
    exact ⟨t,tg,fun x xr br=>pv x (bp x ((bodies t b tb x).mpr ⟨xr,br⟩))⟩
  · rintro ⟨t,tg,tv⟩
    have tq := e.mem.mp (gsub _ tg)
    obtain ⟨b,bP,tb⟩ := kf.2.2 t tq
    exact ⟨b,(hg b).mpr ⟨bP,t,b,tg,tb,fun _ h=>h⟩,fun x xb=>
      tv x ((bodies t b tb x).mp xb).1 ((bodies t b tb x).mp xb).2⟩

include Z ZE in
theorem vp_tree_vote_image (e : FullMap M E) {R F T n v : M.Domain} :
    VpTreeVote (M:=M) R F T n v ↔ VpTreeVote (M:=E) (e.map R) (e.map F) (e.map T) (e.map n) (e.map v) := by
  have ent x : Rd_entry_d n v x ↔ Rd_entry_d (e.map n) (e.map v) (e.map x) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n v x
  constructor
  · intro law x xr br
    obtain ⟨x0,x0r,rfl⟩ := (e.full R x).mp xr
    exact (ent x0).mp (law x0 x0r ((vp_branch_image_iff e).mpr br))
  · intro law x xr br
    exact (ent x).mpr (law _ (e.mem.mpr xr) ((vp_branch_image_iff e).mp br))

include Z in
/-- An actual generic real whose digits are determined by old-tree
votes in a full submodel is itself in the full submodel. The only
inputs are the *actual* old-real carrier and original tree-filter set,
not an external real oracle. -/
theorem vp_capture_real_from_vote (e : FullMap M E)
    {w R F G : M.Domain} {r : E.Domain}
    (rf : E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ t,M.mem t G ∧ VpTreeVote (M:=M) R F t n v) :
    ∃ r0 : M.Domain,e.map r0=r := by
  obtainₛ (point) r0,r0f,r0r := ⟪n ∈ w ↦ v ∈ w | ∃ t ∈ G,VpTreeVote(R,F,t,n,v)⟫ using J
  case value =>
    intro n nw
    obtain ⟨v,vw,nv⟩ := rf.2.2 (e.map n) (e.mem.mpr nw)
    obtain ⟨v0,v0w,ev⟩ := (e.full w v).mp vw
    subst v
    refine ⟨v0,v0w,((read n v0).mp nv).2,?_⟩
    intro u uh
    exact e.inj (rf.1.2 _ _ _ nv ((read n u).mpr ⟨nw,uh⟩))
  have er0 := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full r0f
  refine ⟨r0,?_⟩
  apply er0.1.1.eq_of_pairMember_iff ZE.1 rf.1.1
  intro n v
  constructor
  · intro nv
    obtain ⟨n0,v0,nv0,rfl,rfl⟩ := (image_entries_l e.map e.full r0f.1.1 n v).mp nv
    exact (read n0 v0).mpr ((r0r n0 v0).mp nv0)
  · intro nv
    obtain ⟨n0,n0w,en⟩ := (e.full w n).mp (rf.input_mem_of_pairMember nv)
    obtain ⟨v0,v0w,ev⟩ := (e.full w v).mp (rf.output_mem_of_pairMember nv)
    subst n
    subst v
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n0 v0 r0).mp
      ((r0r n0 v0).mpr ((read n0 v0).mp nv))

#print axioms vp_generic_tree_vote
#print axioms vp_capture_real_from_vote
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
