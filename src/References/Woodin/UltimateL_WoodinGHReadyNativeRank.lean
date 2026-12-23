import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import UltimateL_WoodinGHReadyRankPersistence
import YesMetaZFC.SetTheory.CumulativeRelativeClosure

/-! Relative rank certificates are not upward absolute.  The exact
condition on a larger carrier is closure at the old X, not arbitrary
powerset closure of the smaller model. The same history works throughout
the intervening Jensen layers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem gh_rud_pair {T : M.Domain} (rud : Rd_closed_d T) :
    ∀ a b, M.mem a T → M.mem b T → ∃ p, M.mem p T ∧ Pair_d M p a b :=
  fun _ _ at' bt => rud.exists_l K .pair at' bt at'

include Z in
theorem gh_rud_restriction {T R A B : M.Domain} (rud : Rd_closed_d T)
    (rt : M.mem R T) (at' : M.mem A T) (bt : M.mem B T) :
    ∃ P, M.mem P T ∧ Res0_d P R A B := by
  obtain ⟨C,ct,c⟩ := rud.exists_l K .prod at' bt at'
  obtain ⟨D,dt,d⟩ := rud.exists_l K .diff rt ct rt
  obtain ⟨P,pt,p⟩ := rud.exists_l K .diff rt dt rt
  have law t : M.mem t P ↔ M.mem t R ∧ M.mem t C := by
    refine (p t).trans ?_
    exact ⟨fun ⟨h,k⟩ => ⟨h,Classical.byContradiction fun nh => k ((d t).mpr ⟨h,nh⟩)⟩,
      fun ⟨h,k⟩ => ⟨h,fun td => ((d t).mp td).2 k⟩⟩
  refine ⟨P,pt,fun t ht => ((law t).mp ht).1,
    fun t ht => by obtain ⟨a,b,ha,hb,e⟩ := (c t).mp ((law t).mp ht).2; exact ⟨a,ha,b,hb,e⟩, fun a ha b hb => ?_⟩
  exact ⟨fun ⟨t,hp,tp⟩ => ⟨t,hp,((law t).mp tp).1⟩,
    fun ⟨t,hp,tr⟩ => ⟨t,hp,(law t).mpr ⟨tr,(c t).mpr ⟨a,b,ha,hb,hp⟩⟩⟩⟩

section
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "I" => rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)

set_option maxHeartbeats 2000000 in
theorem gh_native_v_to_rank (α X : (N).Domain) (rank : V_d I α X) :
    Vr_d T α.val X.val := by
  obtain ⟨F,hf,root⟩ := rank
  have fn : (N).IsSetFunctionFromTo I F α X := by
    refine ⟨hf.1.2.1,hf.1.2.2,fun b hb => ?_⟩
    obtain ⟨A,ha⟩ := (hf.1.2.2 b).mp hb
    exact ⟨A,(root A).mpr ⟨b,A,ha,fun _ h => h⟩,ha⟩
  have ent := rt_entry_l tr nt Z.1
  have sub := rt_member_subset_l tr nt
  have fn' := (rt_function_from_l tr nt Z.1 (KP.exists_pair K) (gh_rud_pair Z rud) F α X).mp fn
  have fn0 := fn0_of_function_l K fn'
  refine ⟨X.val,F.val,X.property,F.property,fun t ht =>
    ⟨(rt_ordinal_iff_l tr nt K α).mp hf.1.1,fn0,?_,?_⟩⟩
  · intro b hb Y hy eq
    let b' : (N).Domain := ⟨b,tr α.val α.property b hb⟩
    let Y' : (N).Domain := ⟨Y,tr X.val X.property Y hy⟩
    let t' : (N).Domain := ⟨t,ht⟩
    obtain ⟨P,rest,step⟩ := hf.2 b' hb Y' ((ent b' Y' F).mpr eq)
    constructor
    · intro hit
      obtain ⟨c,A,cp,sa⟩ := (step t').mp hit
      obtain ⟨cb,cf⟩ := (rest.2 c A).mp cp
      exact ⟨c.val,cb,A.val,fn.output_mem_of_pairMember cf,(ent c A F).mp cf,(sub t' A).mp sa⟩
    rintro ⟨c,cb,A,ax,ce,sa⟩
    let c' : (N).Domain := ⟨c,tr b b'.property c cb⟩
    let A' : (N).Domain := ⟨A,tr X.val X.property A ax⟩
    exact (step t').mpr ⟨c',A',(rest.2 c' A').mpr ⟨cb,(ent c' A' F).mpr ce⟩,(sub t' A').mpr sa⟩
  · let t' : (N).Domain := ⟨t,ht⟩
    constructor
    · intro hit
      obtain ⟨b,Y,eq,sy⟩ := (root t').mp hit
      exact ⟨b.val,fn.input_mem_of_pairMember eq,Y.val,fn.output_mem_of_pairMember eq,
        (ent b Y F).mp eq,(sub t' Y).mp sy⟩
    rintro ⟨b,hb,Y,hy,eq,sy⟩
    let b' : (N).Domain := ⟨b,tr α.val α.property b hb⟩
    let Y' : (N).Domain := ⟨Y,tr X.val X.property Y hy⟩
    exact (root t').mpr ⟨b',Y',(ent b' Y' F).mpr eq,(sub t' Y').mpr sy⟩

set_option maxHeartbeats 2000000 in
theorem gh_rank_to_native_v (α X : (N).Domain) (rank : Vr_d T α.val X.val) :
    V_d I α X := by
  obtain ⟨B,F,bt,ft,cert⟩ := rank
  have fn0 := (cert X.val X.property).2.1
  let B' : (N).Domain := ⟨B,bt⟩
  let F' : (N).Domain := ⟨F,ft⟩
  have ent := rt_entry_l tr nt Z.1
  have sub := rt_member_subset_l tr nt
  have fn := (rt_function_from_l tr nt Z.1 (KP.exists_pair K) (gh_rud_pair Z rud) F' α B').mpr
    (fn0_function_l K fn0)
  refine ⟨F',⟨⟨rt_ordinal_l tr nt α (cert X.val X.property).1,fn.1,fn.2.1⟩,?_⟩,?_⟩
  · intro b hb Y eq
    obtain ⟨P,pt,pr⟩ := gh_rud_restriction Z rud ft b.property bt
    let P' : (N).Domain := ⟨P,pt⟩
    have rest := (rt_restriction_l Z.1 (KP.exists_pair K) tr nt (gh_rud_pair Z rud) P' F' b).mpr
      (res0_restriction_l K fn0 pr)
    refine ⟨P',rest,fun t => ?_⟩
    have law := (cert t.val t.property).2.2.1 b.val hb Y.val
      (fn.output_mem_of_pairMember eq) ((ent b Y F').mp eq)
    constructor
    · intro hit
      obtain ⟨c,cb,A,ab,ce,sa⟩ := law.mp hit
      let c' : (N).Domain := ⟨c,tr b.val b.property c cb⟩
      let A' : (N).Domain := ⟨A,tr B bt A ab⟩
      exact ⟨c',A',(rest.2 c' A').mpr ⟨cb,(ent c' A' F').mpr ce⟩,(sub t A').mpr sa⟩
    rintro ⟨c,A,cp,sa⟩
    obtain ⟨cb,cf⟩ := (rest.2 c A).mp cp
    exact law.mpr ⟨c.val,cb,A.val,fn.output_mem_of_pairMember cf,(ent c A F').mp cf,(sub t A).mp sa⟩
  · intro t
    have law := (cert t.val t.property).2.2.2
    constructor
    · intro hit
      obtain ⟨b,hb,Y,hy,eq,sy⟩ := law.mp hit
      let b' : (N).Domain := ⟨b,tr α.val α.property b hb⟩
      let Y' : (N).Domain := ⟨Y,tr B bt Y hy⟩
      exact ⟨b',Y',(ent b' Y' F').mpr eq,(sub t Y').mpr sy⟩
    rintro ⟨b,Y,eq,sy⟩
    exact law.mpr ⟨b.val,fn.input_mem_of_pairMember eq,Y.val,fn.output_mem_of_pairMember eq,
      (ent b Y F').mp eq,(sub t Y).mp sy⟩

include Z tr rud in
theorem gh_native_v_sat {d} (ρ : Env (N) d) (α X : Term d) :
    Formula.satisfies ρ (v_m kpair_convention_l α X) ↔
      Vr_d T (α.eval ρ).val (X.eval ρ).val :=
  (v_sat_l I (rt_model_ext_l Z.1 tr nt) ρ α X).trans
    ⟨gh_native_v_to_rank Z tr nt rud _ _,gh_rank_to_native_v Z tr nt rud _ _⟩
end
#print axioms gh_native_v_to_rank
#print axioms gh_rank_to_native_v
#print axioms gh_native_v_sat
end UltimateL.Intro.RankMarker
