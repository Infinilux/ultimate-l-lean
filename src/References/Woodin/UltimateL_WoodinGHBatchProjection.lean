import UltimateL_WoodinGHBatchMaps

/-! Coherence holds on every input, including inputs with witnesses.
When the join has no branch, the full assignment gives joint
completeness of the same tower. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {D L E s f X : M.Domain} (hw : M.IsOmega ω)
  (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
  (ord : M.IsOrdinal B) (bk : M.mem B κ)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω B D U κ s X)
variable (maps : ∀ s f, Rd_entry_d s f E ↔ M.mem s I ∧ GhBatchMap Z ω P Q e N B D U κ F p s f)
  (data : GhAssignments Z ω κ p I L E)

include wk pair inj schedule index tab alpha hw reg sources maps data in
theorem gh_batch_row {V : M.Domain} (sf : Fn0_d n ω s)
    (row : GhClubRow (M := M) ω κ p L E s V) :
    ∃ A R X f Y, GhStage (M := M) ω B D U κ n s A R X ∧
      GhBatch Z ω P Q e N κ F p n A X f ∧ Rq_words_d n p Y ∧ Fn0_d X Y f ∧
      GhClubImage (M := M) κ X Y f V ∧ Maximal_d (ℳ := M) Y V := by
  obtain ⟨Y,yw,v,_⟩ := gh_club_row_measure Z hw wk reg data sf row
  obtain ⟨m,_,X,t,Y',sm,sa,st,yw',left⟩ := row
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain rfl := Z.1.eq_of_same_members Y Y' fun a => (yw a).trans (yw' a).symm
  obtain ⟨_,i,iw,si,A,R,h⟩ := (sources s X).mp sa
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K si).2.1
  obtain ⟨g,gf,enc⟩ := gh_batch Z wk pair inj schedule index tab alpha
    ((hw.isOrdinal K).transitive n iw) h.2.2 yw
  obtain rfl := gh_batch_eq Z h sf ((maps s t).mp st).2 enc
  exact ⟨A,R,X,t,Y,h,enc,yw,gf,left,v⟩

include wk pair inj schedule index tab alpha hw reg sources maps data in
theorem gh_batch_projects {x R Y V W : M.Domain}
    (xf : Fn0_d l ω x) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (nw : M.mem n ω) (nl : M.MemberSubset n l)
    (stage : GhStage (M := M) ω B D U κ l x A R X)
    (enc : GhBatch Z ω P Q e N κ F p l A X f) (yw : Rq_words_d l p Y) (ff : Fn0_d X Y f)
    (image : GhClubImage (M := M) κ X Y f V) (v : Maximal_d (ℳ := M) Y V)
    (row : GhClubRow (M := M) ω κ p L E s W) : Rq_project_at_d p n l W V := by
  obtain ⟨A',R',X',g,Y',h,res,bw,gf,left,w⟩ :=
    gh_batch_row Z wk pair inj schedule index tab alpha hw reg sources maps data sf row
  apply gh_image_projects Z ff nl bw yw left image w v
  intro c _ a ax ac b ab
  have on' := (hw.isOrdinal K).mem nw
  obtain ⟨ea,same⟩ := gh_carrier_cut Z stage.1 on' nl xf sf sx h.1
  obtain ⟨d,gd,dc,values⟩ := gh_restrict_correct Z stage.2.1 h.2.1 ea ((stage.2.2 a).mp ax) ac
  have dx := (h.2.2 d).mpr gd
  obtain ⟨r,rb,dr⟩ := gf.2.1 d dx
  exact ⟨d,r,dx,dc,dr,rb,gh_batch_restrict Z inj schedule hw ((gh_batch_read Z enc).mp ab).2
    nl on' same values ((gh_batch_read Z res).mp dr).2⟩

variable {x M₀ F₀ : M.Domain} (xf : Fn0_d ω ω x)
    (table : ∀ s V, Rd_entry_d s V F₀ ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L E s V)
    (read : ∀ n V, Rd_entry_d n V M₀ ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F₀ n V)

include wk pair inj schedule index tab alpha hw reg sources maps data xf table read in
theorem gh_batch_coherent : Td_coherent_tower_d p M₀ := by
  intro n m W V nw mv nm
  obtain ⟨no,s,sf,sx,sw⟩ := (read n W).mp nw
  obtain ⟨_,t,tf,tx,tv⟩ := (read m V).mp mv
  obtain ⟨_,_,_,_,_,h,enc,yw,ff,image,v⟩ :=
    gh_batch_row Z wk pair inj schedule index tab alpha hw reg sources maps data tf ((table t V).mp tv).2
  exact gh_batch_projects Z wk pair inj schedule index tab alpha hw reg sources maps data tf sf
    (gh_word_cut Z sf tf (fn0_function_l K xf).1 sx tx nm) no nm h enc yw ff image v ((table s W).mp sw).2

include wk pair inj schedule index tab alpha hw reg weak ord bk sources maps data xf table read in
theorem gh_batch_joint {G : M.Domain} (prod : M.IsCartesianProduct J D ω B)
    (words : Fseq_space_d J ω D G) (tree : Tree_d G U)
    (no : ¬ Tp_projection_d J ω ω D G U x) : GhJointThread (M := M) ω p M₀ := by
  have refl : M.MemberSubset ω ω := fun _ h => h
  obtain ⟨A,R,X,h⟩ := gh_stage Z hw B D U κ x refl
  have order := gh_carrier_branch_order Z hw ord prod words tree xf no h.1 h.2.1
  obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw refl h.1 reg.isCardinal.1 wk bk
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J ω p
  have yw := (rq_words_l Z).mpr ys
  obtain ⟨f,ff,enc⟩ := gh_batch Z wk pair inj schedule index tab alpha refl h.2.2 yw
  obtain ⟨V,image,v,comp⟩ := gh_image_measure Z hw wk reg
    (gh_small_correct_rich Z hw wk reg vk small order h.2.2)
    (gh_weak_all_colors Z hw wk reg weak vk small order h.2.2) ff
  have lift : Nonempty (GhFullTowerLift ω p M₀ κ) := by
    refine ⟨⟨Y,V,yw,v,comp,?_⟩⟩
    intro n W nw
    obtain ⟨nw',s,sf,sx,sw⟩ := (read n W).mp nw
    exact gh_batch_projects Z wk pair inj schedule index tab alpha hw reg sources maps data xf sf sx
      nw' ((hw.isOrdinal K).transitive n nw') h enc yw ff image v ((table s W).mp sw).2
  obtain ⟨a⟩ := lift
  refine gh_full_measure_gives_joint_thread Z wk a ?_
  intro n W nw
  obtain ⟨_,s,sf,_,sw⟩ := (read n W).mp nw
  obtain ⟨Y',w,u,_⟩ := gh_club_row_measure Z hw wk reg data sf ((table s W).mp sw).2
  exact ⟨Y',w,u⟩

#print axioms gh_batch_row
#print axioms gh_batch_projects
#print axioms gh_batch_coherent
#print axioms gh_batch_joint
end UltimateL.Intro.RankMarker
