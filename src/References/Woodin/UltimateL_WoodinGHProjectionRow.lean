import UltimateL_WoodinGHJoinRestriction

/-! For locality use the fixed join with the full witness tree.
For completeness use the real join. The two measures coincide by
restriction and maximality. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q B e N κ I C F p l A a U H T J₀ D G V s L b : M.Domain}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo J e Q B)
    (schedule : GhSchedule (M := M) ω N) (tab : Fn0_d I C F)
    (tree : Tree_d H T) (supp : GhFiniteSupport (M := M) ω P Q T F)
    (full : GhJoinTree Z ω P Q H J₀ B e D G U)
    (thin : GhJoinTree Z ω P Q T J₀ B e D G V)
variable (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal B) (bk : M.mem B κ)
    (pair : M.IsCartesianProduct J Q ω P) (index : Fseq_space_d J ω ω I)
    (alpha : GhAlphabet Z ω P κ F p)

set_predicate GhProjectRow / ghProjectRow_m (ω P Q e N B D U κ F p s μ) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ ∃ A R X f Y, GhStage(ω,B,D,U,κ,n,s,A,R,X) ∧
    GhBatch(ω,P,Q,e,N,κ,F,p,n,A,X,f) ∧ Rq_words_d(n,p,Y) ∧ GhClubImage(κ,X,Y,f,μ)⟫

include hw inj schedule tab tree supp full thin wk reg weak ord bk pair index alpha in
set_option maxHeartbeats 1000000 in
theorem gh_project_row {n R X f Y μ : M.Domain} (nw : M.mem n ω) (sf : Fn0_d n ω s)
    (stage : GhStage (M := M) ω B D V κ n s A R X)
    (enc : GhBatch Z ω P Q e N κ F p n A X f) (yw : Rq_words_d n p Y) (ff : Fn0_d X Y f)
    (im : GhClubImage (M := M) κ X Y f μ) (maxμ : Maximal_d (ℳ := M) Y μ) :
    GhProjectRow Z ω P Q e N B D U κ F p s μ := by
  have sub := (hw.isOrdinal K).transitive.memberSubset nw
  obtain ⟨A',R',X',h⟩ := gh_stage Z hw B D U κ s sub
  obtain ⟨g,gf,code⟩ := gh_batch Z wk pair inj schedule index tab alpha sub h.2.2 yw
  obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw sub h.1 reg.isCardinal.1 wk bk
  have order := gh_carrier_finite_order Z hw ord h.1 nw h.2.1
  obtain ⟨η,image,maxη,_⟩ := gh_image_measure Z hw wk reg
    (gh_small_correct_rich Z hw wk reg vk small order h.2.2)
    (gh_weak_all_colors Z hw wk reg weak vk small order h.2.2) gf
  have incl : M.MemberSubset A A' := by
    intro v va
    obtain ⟨i,hi,vf,u,uf,us,q,qt,k⟩ := (stage.1 v).mp va
    exact (h.1 v).mpr ⟨i,hi,vf,u,uf,us,q,gh_join_subset Z tree full thin q qt,k⟩
  have le : M.MemberSubset μ η := by
    intro d dm
    obtain ⟨dy,c,hc,test⟩ := (im d).mp dm
    refine (image d).mpr ⟨dy,c,hc,?_⟩
    intro a ha ac r ar
    obtain ⟨b,gb,bc,same⟩ := gh_restrict_correct Z h.2.1 stage.2.1 incl ((h.2.2 a).mp ha) ac
    have bx := (stage.2.2 b).mpr gb
    obtain ⟨t,_,bt⟩ := ff.2.1 b bx
    obtain rfl := gh_join_thin_word Z inj schedule tab tree supp full thin wk h.1 stage.1
      incl gb.1 same ((gh_batch_read Z code).mp ar).2 ((gh_batch_read Z enc).mp bt).2
    exact test b bx bc r bt
  obtain rfl := Z.1.eq_of_same_members μ η fun a => ⟨le a,maxμ.2.2 η maxη.1 maxη.2.1 le a⟩
  exact ⟨n,nw,sf,A',R',X',g,Y,h,code,yw,image⟩

set_predicate GhSlotsAgree / ghSlotsAgree_m (N n F G) in M :=
  ⟪∀ i ∈ n, ∀ t, rd_entry0_sat_l(i,t,N) → ∀ μ,
    (rd_entry0_sat_l(t,μ,F) ↔ rd_entry0_sat_l(t,μ,G))⟫

theorem gh_batch_congr {F' X f : M.Domain} (agree : GhSlotsAgree (M := M) N l F F') :
    GhBatch Z ω P Q e N κ F p l A X f ↔ GhBatch Z ω P Q e N κ F' p l A X f := by
  unfold GhBatch
  refine forall_congr' fun d => iff_congr Iff.rfl (exists_congr fun b =>
    and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_)
  unfold GhBatchWord
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun y =>
    iff_congr Iff.rfl (and_congr_right fun hi => ?_)
  unfold GhScheduled
  exact exists_congr fun v => exists_congr fun _ => exists_congr fun μ => exists_congr fun _ =>
    and_congr_right fun iv => and_congr_right fun _ => and_congr (agree i hi v iv μ) Iff.rfl

theorem gh_project_unique {F' μ η : M.Domain} (sf : Fn0_d l ω s)
    (agree : GhSlotsAgree (M := M) N l F F')
    (left : GhProjectRow Z ω P Q e N B D U κ F p s μ)
    (right : GhProjectRow Z ω P Q e N B D U κ F' p s η) : μ = η := by
  obtain ⟨n,_,sn,A,R,X,f,Y,h,enc,yw,im⟩ := left
  obtain ⟨m,_,sm,A',R',X',g,Y',k,res,zw,ig⟩ := right
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sn).2.1
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨rfl,rfl,rfl⟩ := gh_stage_unique Z h k
  have fg := (gh_batch_congr Z agree).mp enc
  obtain rfl := Z.1.eq_of_same_members f g fun d => (fg d).trans (res d).symm
  obtain rfl := Z.1.eq_of_same_members Y Y' fun d => (yw d).trans (zw d).symm
  exact Z.1.eq_of_same_members μ η fun d => (im d).trans (ig d).symm

#print axioms gh_project_row
#print axioms gh_batch_congr
#print axioms gh_project_unique
end UltimateL.Intro.RankMarker
