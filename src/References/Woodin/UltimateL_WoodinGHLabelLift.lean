import UltimateL_WoodinGHStageTables

/-! # The full branch lift from correct-type assignments

A negative real determines one well-ordered section. Its correct
assignments restrict into all finite rows without leaving a given
club. Consequently the lifts use the same finite measures for every
real extending each prefix. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q T κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q T κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q T κ F p s f)

include hw wk reg weak ord pk index tab alpha sources maps in
theorem gh_stage_assignments {B E : M.Domain} (lf : Fn0_d I B L) (df : Fn0_d I E D) :
    GhAssignments Z ω κ p I L D := by
  have row s X (sx : Rd_entry_d s X L) :
      (∀ Y, Oc_club_d κ Y → ∃ a, M.mem a X ∧ GhInside a Y) ∧ GhPartition (M := M) κ X := by
    obtain ⟨_,n,nw,_,A,R,car,kb,xs⟩ := (sources s X).mp sx
    obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw ((hw.isOrdinal K).transitive n nw) car
      reg.isCardinal.1 wk pk
    have order := gh_carrier_finite_order Z hw ord car nw kb
    exact ⟨gh_small_correct_rich Z hw wk reg vk small order xs,
      gh_weak_all_colors Z hw wk reg weak vk small order xs⟩
  exact ⟨index,⟨B,lf⟩,⟨E,df⟩,fun s n X f _ nw sf sx sm =>
    gh_table_values Z hw wk index tab alpha nw sf ((sources s X).mp sx).2 ((maps s f).mp sm).2,
    fun s X sx => (row s X sx).1,fun s X sx => (row s X sx).2⟩

include Z in
theorem gh_restrict_correct {A B R S a Y : M.Domain}
    (long : GhKB (M := M) ω A R) (short : GhKB (M := M) ω B S)
    (sub : M.MemberSubset B A) (good : GhCorrect (M := M) ω κ A R a) (ay : GhInside a Y) :
    ∃ b, GhCorrect (M := M) ω κ B S b ∧ GhInside b Y ∧
      ∀ v, M.mem v B → ∀ r, Rd_entry_d v r a ↔ Rd_entry_d v r b := by
  obtainₛ (point) h,hf,read := ⟪i ∈ B ↦ j ∈ A | GhEqual(i,j)⟫ using J
  case value => exact fun i ib => ⟨i,sub i ib,rfl,fun _ e => e⟩
  have fn := fn0_of_function_l K hf
  obtain ⟨b,comp,gb,by'⟩ := gh_correct_reindex Z good fn (S := S) (by
    intro i j u v iu jv ij
    obtain ⟨ib,rfl⟩ := (read i u).mp iu
    obtain ⟨jb,rfl⟩ := (read j v).mp jv
    exact (gh_kb_read Z long).mpr ⟨sub i ib,sub j jb,((gh_kb_read Z short).mp ij).2.2⟩) ay
  exact ⟨b,gb,by',fun v vb r => (comp.value_l fn good.1 ((read v v).mpr ⟨vb,rfl⟩)).symm⟩

include hw wk index tab alpha sources maps in
theorem gh_branch_cut {A R X a b n s B g Y : M.Domain}
    (stage : GhStage (M := M) ω P Q T κ ω x A R X) (xf : Fn0_d ω ω x)
    (nw : M.mem n ω) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (sb : Rd_entry_d s B L) (sg : Rd_entry_d s g D)
    (ax : M.mem a X) (ay : GhInside a Y) (enc : GhEncoding (M := M) ω P κ F p ω x A a b) :
    ∃ l r, M.mem l B ∧ GhInside l Y ∧ Rd_entry_d l r g ∧ M.MemberSubset r b := by
  obtain ⟨_,m,_,sm,E,U,h⟩ := (sources s B).mp sb
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  have ow := hw.isOrdinal K
  have sub := ow.transitive n nw
  obtain ⟨ea,same⟩ := gh_carrier_cut Z stage.1 (ow.mem nw) sub xf sf sx h.1
  obtain ⟨l,gl,ly,values⟩ := gh_restrict_correct Z stage.2.1 h.2.1 ea ((stage.2.2 a).mp ax) ay
  obtain ⟨V,vs⟩ := ZF.exists_functionSpace Z J n p
  obtain ⟨f,ff,code⟩ := gh_encoder Z wk index tab alpha sf sub (ow.mem nw) h.2.2 ((rq_words_l Z).mpr vs)
  obtain rfl := gh_stage_map Z h sf ((maps s g).mp sg).2 code
  have lb := (h.2.2 l).mpr gl
  obtain ⟨r,_,lr⟩ := ff.2.1 l lb
  exact ⟨l,r,lb,ly,lr,gh_encoding_restrict Z enc sub sx same values ((gh_encoder_read Z code).mp lr).2⟩

include hw wk reg weak ord pk index tab alpha sources maps in
theorem gh_label_lift (pair : M.IsCartesianProduct J Q ω P) (space : Fseq_space_d J ω Q H)
    (tree : Tree_d H T) (prod : M.IsCartesianProduct J W ω p) (words : Fseq_space_d J ω W G)
    (label : GhLabelTree (M := M) ω P κ Q T F p W G S)
    (xf : Fn0_d ω ω x) (no : ¬ Tp_projection_d J ω ω Q H T x) :
    Nonempty (GhBranchAssignments (M := M) ω κ p L D W G S x) := by
  have refl : M.MemberSubset ω ω := fun _ h => h
  obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ x refl
  have order := gh_carrier_branch_order Z hw ord pair space tree xf no h.1 h.2.1
  obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw refl h.1 reg.isCardinal.1 wk pk
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J ω p
  have ys' := (rq_words_l Z).mpr ys
  obtain ⟨f,ff,code⟩ := gh_encoder Z wk index tab alpha xf refl (hw.isOrdinal K) h.2.2 ys'
  refine ⟨⟨X,f,Y,ys',ff,gh_small_correct_rich Z hw wk reg vk small order h.2.2,
    gh_weak_all_colors Z hw wk reg weak vk small order h.2.2,?_,?_⟩⟩
  · intro a b ab
    obtain ⟨ax,enc⟩ := (gh_encoder_read Z code).mp ab
    obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z prod xf enc.1
    have run := gh_encoding_run Z hw reg.isCardinal.1 tab h.1 h.2.1 ((h.2.2 a).mp ax) enc xf
      refl (hw.isOrdinal K) space tree
    exact ⟨q,qf,(gh_label_branch Z hw words label xf enc.1 qf zip).mpr run,zip⟩
  · intro n s B g nw sf sx sb sg _ _ a ax ay b ab
    exact gh_branch_cut Z hw wk index tab alpha sources maps h xf nw sf sx sb sg ax ay
      ((gh_encoder_read Z code).mp ab).2

#print axioms gh_stage_assignments
#print axioms gh_restrict_correct
#print axioms gh_branch_cut
#print axioms gh_label_lift
end UltimateL.Intro.RankMarker
