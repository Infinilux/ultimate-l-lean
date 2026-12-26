import UltimateL_WoodinGHColumnUB
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! From a complete measure on full witness words to genuine strong
homogeneity. The full measure may vary with the projecting real, and
is not presumed principal or chosen from any countable fixed pool. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- One original measure on full witness words projects to all the
finite measures of the particular tower. No compatibility between
different reals' full measures is required or implied. -/
structure GhFullTowerLift (w p N κ : M.Domain) where
  Y : M.Domain
  V : M.Domain
  words : Rq_words_d w p Y
  ultra : Maximal_d (ℳ := M) Y V
  complete : Ed_complete_d κ Y V
  projection : ∀ n U, Rd_entry_d n U N → Rq_project_at_d p n w U V

set_predicate GhFullThreadPull / ghFullThreadPull_m (n p Y A D) in M :=
  ⟪∀ b, b ∈ D ↔ b ∈ Y ∧ ∃ r ∈ A, Fn0_d(n,p,r) ∧ r ⊆ b⟫

include Z in
private theorem gh_full_thread_pull_exists {w p N κ n U A : M.Domain}
    (lift : GhFullTowerLift w p N κ) (nU : Rd_entry_d n U N) (aU : M.mem A U)
    (ultra : ∀ n U, Rd_entry_d n U N →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U) :
    ∃ D, M.mem D lift.V ∧ GhFullThreadPull n p lift.Y A D := by
  obtain ⟨X,Y,xx,yy,proj⟩ := lift.projection n U nU
  obtain rfl : Y = lift.Y := Z.1.eq_of_same_members _ _ (fun b => (yy b).trans (lift.words b).symm)
  obtain ⟨X',xx',mu⟩ := ultra n U nU
  obtain rfl : X' = X := Z.1.eq_of_same_members _ _ (fun b => (xx' b).trans (xx b).symm)
  have aX := mu.1.1 A aU
  obtain ⟨D,law,dV⟩ := proj A aX
  exact ⟨D,dV.mp aU,fun b => (law b).trans
    (and_congr_right fun _ => exists_congr fun r =>
      ⟨fun ⟨rA,rb⟩ => ⟨rA,(xx r).mp (aX r rA),rb⟩,fun ⟨rA,_,rb⟩ => ⟨rA,rb⟩⟩)⟩

set_option maxHeartbeats 650000 in
include Z in
theorem gh_full_measure_gives_joint_thread {w p N κ : M.Domain}
    (wk : M.mem w κ) (lift : GhFullTowerLift w p N κ)
    (ultra : ∀ n U, Rd_entry_d n U N →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U) :
    Rq_thread_complete_d w p N := by
  intro C A tests large
  let Y := lift.Y
  let V := lift.V
  obtainₛ (point) F,ff,read := ⟪n ∈ w ↦ D ∈ V |
    ∃ E, rd_entry0_sat_l(n,E,A) ∧ GhFullThreadPull(n,p,Y,E,D)⟫ using J
  case value =>
    intro n nw
    obtain ⟨E,_,ne⟩ := tests.2.1 n nw
    obtain ⟨U,nU,eU⟩ := large n E ne
    obtain ⟨D,dV,law⟩ := gh_full_thread_pull_exists Z lift nU eU ultra
    refine ⟨D,dV,⟨E,ne,law⟩,?_⟩
    rintro D' ⟨E',ne',law'⟩
    have eq : E' = E := (fn0_function_l K tests).1.2 _ _ _ ne' ne
    subst E'
    exact Z.1.eq_of_same_members _ _ (fun b => (law b).trans (law' b).symm)
  obtain ⟨D,dV,inter⟩ := lift.complete w wk F (fn0_of_function_l K ff)
  obtain ⟨b,bd⟩ := lift.ultra.2.1 D dV
  refine ⟨b,(lift.words b).mp ((inter b).mp bd).1,?_⟩
  intro n E ne
  have nw := (tests.bound_l ne).1
  obtain ⟨Q,qV,nq⟩ := ff.2.2 n nw
  obtain ⟨E',ne',law⟩ := ((read n Q).mp nq).2
  have eq : E' = E := (fn0_function_l K tests).1.2 _ _ _ ne' ne
  subst E'
  exact ((law b).mp (((inter b).mp bd).2 n nw Q qV nq)).2

set_option maxHeartbeats 650000 in
include Z in
theorem gh_full_measure_gives_coherence {w p N κ : M.Domain}
    (nw : ∀ n U, Rd_entry_d n U N → M.MemberSubset n w) (lift : GhFullTowerLift w p N κ) :
    Td_coherent_tower_d p N := by
  intro n m U V nU mV nm
  obtain ⟨X,R,xx,rr,pU⟩ := lift.projection n U nU
  obtain ⟨Y,S,yy,ss,pV⟩ := lift.projection m V mV
  obtain rfl : R = lift.Y := Z.1.eq_of_same_members _ _ (fun b => (rr b).trans (lift.words b).symm)
  obtain rfl : S = lift.Y := Z.1.eq_of_same_members _ _ (fun b => (ss b).trans (lift.words b).symm)
  refine ⟨X,Y,xx,yy,?_⟩
  intro A aX
  obtainₛ B,law := ⟪b ∈ Y | ∃ r ∈ A, r ⊆ b⟫
  have bY : M.MemberSubset B Y := fun b hb => ((law b).mp hb).1
  obtain ⟨C,rc,ac⟩ := pU A aX
  obtain ⟨D,rd,bd⟩ := pV B bY
  have point (f : M.Domain) (fy : M.mem f lift.Y) :
      (∃ r, M.mem r A ∧ M.MemberSubset r f) ↔ (∃ b, M.mem b B ∧ M.MemberSubset b f) := by
    constructor
    · rintro ⟨r,ra,rf⟩
      have full := fn0_function_l K ((lift.words f).mp fy)
      obtain ⟨b,cut⟩ := ZF.exists_restriction Z J f m
      have bf := cut.isSetFunctionFromTo full (nw m V mV)
      have bf' := (ds_restrict_iff_l J bf full.1).mp cut
      have rb : M.MemberSubset r b := by
        intro q qr
        have rn := (xx r).mp (aX r ra)
        obtain ⟨i,ino,u,_,pair⟩ := rn.1 q qr
        obtain ⟨q',pair',q'b⟩ := (cut.2 i u).mpr ⟨nm i ino,⟨q,pair,rf q qr⟩⟩
        exact kpair_unique_l M Z.1 pair' pair ▸ q'b
      exact ⟨b,(law b).mpr ⟨(yy b).mpr (fn0_of_function_l K bf),r,ra,rb⟩,bf'⟩
    · rintro ⟨b,bb,bf⟩
      obtain ⟨_,r,ra,rb⟩ := (law b).mp bb
      exact ⟨r,ra,fun q qr => bf q (rb q qr)⟩
  have eq : C = D := Z.1.eq_of_same_members _ _ fun f =>
    (rc f).trans ((and_congr_right (point f)).trans (rd f).symm)
  have mem_eq : M.mem C lift.V ↔ M.mem D lift.V := by rw [eq]
  exact ⟨B,law,ac.trans (mem_eq.trans bd.symm)⟩

/-- The full measure regards a set of genuinely zipped branches as
large. This is a branch-local measure certificate, not a family of
finite section assertions or a joint-thread hypothesis. -/
structure GhFullBranchLift (w p Q G T x N κ : M.Domain) extends GhFullTowerLift w p N κ where
  good : ∃ D, M.mem D V ∧ ∀ b, M.mem b D →
    ∃ q, Fn0_d w Q q ∧ Branch_d G T q ∧ Td_zip_d x b q

set_option maxHeartbeats 650000 in
include Z in
theorem gh_full_measure_gives_sections {w p Q G T x N κ C : M.Domain}
    (hw : M.IsOmega w) (xf : Fn0_d w w x) (space : Fseq_space_d J w Q G)
    (nf : Fn0_d w C N) (lift : GhFullBranchLift w p Q G T x N κ) :
    ∀ n, M.mem n w → ∃ E, Td_section_test_d w p Q T x N n E := by
  intro n nw
  obtain ⟨U,_,nU⟩ := nf.2.1 n nw
  obtain ⟨s,sf,sCut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
  have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sCut
  obtain ⟨X,Y,xx,yy,proj⟩ := lift.projection n U nU
  obtain rfl : Y = lift.Y := Z.1.eq_of_same_members _ _ (fun b => (yy b).trans (lift.words b).symm)
  obtainₛ E,tag := ⟪r ∈ X | ∃ q ∈ T, Fn0_d(n,Q,q) ∧ Td_zip_d(s,r,q)⟫
  have subEX : M.MemberSubset E X := fun r er => ((tag r).mp er).1
  obtain ⟨B,law,test⟩ := proj E subEX
  obtain ⟨L,lV,good⟩ := lift.good
  have lb : M.MemberSubset L B := by
    intro b bl
    have bys := lift.ultra.1.1 L lV b bl
    obtain ⟨q,qf,qb,zip⟩ := good b bl
    have bf := (lift.words b).mp bys
    obtain ⟨r,rf,rCut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
    obtain ⟨t,tf,tCut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K qf) nw
    have tT := qb t ((space t).mpr ⟨n,nw,tf⟩)
      ((ds_restrict_iff_l J tf (fn0_function_l K qf).1).mp tCut)
    have re := (tag r).mpr ⟨(xx r).mpr (fn0_of_function_l K rf),t,tT,fn0_of_function_l K tf,
      Td_zip_d.restrict_l Z zip sCut rCut tCut⟩
    exact (law b).mpr ⟨bys,r,re,(ds_restrict_iff_l J rf (fn0_function_l K bf).1).mp rCut⟩
  have bv := lift.ultra.1.2.2.1 L B lV lb (fun b bb => ((law b).mp bb).1)
  exact ⟨E,U,X,s,nU,test.mpr bv,xx,fn0_of_function_l K sf,sx,tag⟩

#print axioms gh_full_measure_gives_joint_thread
#print axioms gh_full_measure_gives_coherence
#print axioms gh_full_measure_gives_sections
end UltimateL.Intro.RankMarker
