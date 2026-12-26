import UltimateL_WoodinGHLocalHullSetup
import UltimateL_WoodinGHLocalHullStep
import UltimateL_WoodinGHLocalHullRun
import UltimateL_WoodinGHLocalHullRange
import UltimateL_WoodinGHLocalHullClosure
import UltimateL_WoodinGHLocalSeedBase
import UltimateL_WoodinGHNestedReady

/-! No auxiliary hull or chart is assumed. The finite actual hull and
its real chart can be constructed in the original ready level from
any actual smaller ready level with the same native decoder.
This contradicts signed minimality for the *same* fixed x, f, g. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Sealing.Reduction

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z

variable {w R x f g X S β A : M.Domain}

include Z in
set_option maxHeartbeats 2800000 in
theorem gh_local_fixed_at_proper_ready
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (seed : Seed (M := M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    {γ C : M.Domain} (γX : M.mem γ X) (cX : M.mem C X) (lev : Ja_d S γ C)
    (sc : M.mem S C) (cReady : GhReadyAt (M := M) S C sc)
    (cRoot : GhNativeRootDecoder (M := M) C x decode) :
    ∃ E, M.mem E X ∧ M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R := by
  have trS := seed.transitive
  have trX := ja_transitive_l S K₁ trS up.2
  have trC := ja_transitive_l S K₁ trS lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z up trX sX ready
  have wb := gh_native_ready_above_omega Z real seed up trX sX ready
  have cross := limit_cross_values_of_native Z lim.1 trX sX (fun i h => ((ord i).mp h).1) ready.2.1
  have cLim := (gh_native_jensen_ready_height Z lev trC sc cReady).1
  have pos : ∃ v, M.mem v γ := ⟨w,gh_native_ready_above_omega Z real seed lev trC sc cReady⟩
  have rS : M.mem R S := by
    obtain ⟨p,pa,_,ps,_⟩ := seed
    exact trS p ps R ((pa R).mpr (.inr rfl))
  have rX := trX S sX R rS
  have xrud := plain_jensen_limit_rud Z lim up
  have crud := plain_jensen_limit_rud Z cLim lev
  have pairC : ∀ a, M.mem a C → ∀ b, M.mem b C → ∃ p, M.mem p C ∧ KPair_d M p a b := by
    intro a ac b bc
    obtain ⟨p,hp⟩ := J.total a b
    exact ⟨p,crud .opair a b a ac bc ac p (rd_opair_value_l Z.1 hp),hp⟩
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨o,os,ow⟩ := real.1.1.2 z zw
  have zo : z ≠ o := by
    intro e
    subst o
    exact empty z os.predecessor_mem
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real xrud rX
  have fX := trX R rX f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gX := trX R rX g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨FS,fsX,fs,onto⟩ := gh_local_seed_surj Z real idx lim up sX ar seed
  obtain ⟨Init,initX,initF,initAll,initS⟩ := gh_local_seed_base_from_chart Z real idx lim trS up
    rX cX sc (trC S sc) fsX fs onto
  obtain ⟨B,T,Vt,bX,tX,vX,product,vr,stock⟩ := gh_local_hull_stock Z real idx empty zw os ow
    lim trS up sX ready rX cX γX pos lev sc fsX fs onto
  let v := gh_hull_step_params (M := M) w R C f g z o S T Vt B
  have vLocal : ∀ i, M.mem (v i) X := by
    refine Fin.cases wX ?_
    refine Fin.cases rX ?_
    refine Fin.cases cX ?_
    refine Fin.cases fX ?_
    refine Fin.cases gX ?_
    refine Fin.cases (trX w wX z zw) ?_
    refine Fin.cases (trX w wX o ow) ?_
    refine Fin.cases sX ?_
    refine Fin.cases tX ?_
    refine Fin.cases vX ?_
    exact Fin.cases bX (fun i => i.elim0)
  have tf i G (h : Rd_entry_d i G T) := (stock.2.1 i G h).2.2.2
  obtain ⟨_,Y,trW,yX,wy,initY,vY⟩ := gh_local_hull_ready_support Z v real.1 wb lim trS up cross initX vLocal
  have total := gh_local_hull_step Z (fun _ => Init) real idx zw zo sc pairC stock.1 tf vr product
    (real.1.isLimitOrdinal K) trW wy vY
  obtain ⟨Q,V,qX,space,qf,zero,run⟩ := gh_local_hull_run_on_support Z GhLocalHullStepSchema v real.1 empty zw lim trS up
    wX vLocal initX yX initY initF total
  obtain ⟨H,F,hX,hFX,sub,hfn,honto,hit⟩ := gh_local_hull_range Z real idx zw lim trS up rX cX qX qf
    (fun G => (space G).mp)
  have sH := (hit S).mpr ⟨z,zw,Init,zero,initS⟩
  have sAll : M.MemberSubset S H := fun y ys => (hit y).mpr ⟨z,zw,Init,zero,initAll y ys⟩
  have fnG i G (h : Rd_entry_d i G Q) := (space G).mp (qf.output_mem_of_pairMember h)
  have act i j G G' (succ : M.SuccessorOf j i) (ig : Rd_entry_d i G Q) (jg : Rd_entry_d j G' Q) :=
    (gh_hull_step_denote Z w R C f g z o S T Vt B G G' (fun _ => Init)).mp (run i j G G' succ ig jg)
  have closed := gh_local_hull_queries_of_run Z real.1 sc sH sub qf hit stock
    (keep := by
      intro i j G G' succ ig jg a y ar ay
      have yc := (fnG i G ig).output_mem_of_pairMember ay
      obtain ⟨t,h,r,tr,hr,rr,outer,inner,digit⟩ := gh_local_hull_instruction Z real idx zw zw ar ar
      refine ⟨r,rr,((act i j G G' succ ig jg).2 r rr y yc).mpr ?_⟩
      exact (gh_hull_act_iff Z ..).mpr ⟨t,tr,h,hr,a,ar,a,ar,z,zw,outer,inner,digit,.inl ⟨rfl,ay⟩⟩)
    (pair := by
      intro i j G G' succ ig jg a b u v p ar br au bv pp
      have uc := (fnG i G ig).output_mem_of_pairMember au
      have vc := (fnG i G ig).output_mem_of_pairMember bv
      have pc := crud .opair u v u uc vc uc p (rd_opair_value_l Z.1 pp)
      obtain ⟨t,h,r,tr,hr,rr,outer,inner,digit⟩ := gh_local_hull_instruction Z real idx zw ow ar br
      refine ⟨r,rr,((act i j G G' succ ig jg).2 r rr p pc).mpr ?_⟩
      exact (gh_hull_act_iff Z ..).mpr ⟨t,tr,h,hr,a,ar,b,br,o,ow,outer,inner,digit,
        .inr (.inl ⟨rfl,u,uc,v,vc,au,bv,pp⟩)⟩)
    (app := by
      intro i j G G' succ ig jg k L a b t s y kl ar br at' ps sy
      obtain ⟨kw,kz,ko,lf⟩ := stock.2.1 k L kl
      have tc := (fnG i G ig).output_mem_of_pairMember at'
      have yc := lf.output_mem_of_pairMember sy
      have sb := (product s).mpr ⟨t,tc,b,br,ps⟩
      obtain ⟨p,h,r,pr,hr,rr,outer,inner,digit⟩ := gh_local_hull_instruction Z real idx zw kw ar br
      refine ⟨r,rr,((act i j G G' succ ig jg).2 r rr y yc).mpr ?_⟩
      exact (gh_hull_act_iff Z ..).mpr ⟨p,pr,h,hr,a,ar,b,br,k,kw,outer,inner,digit,
        .inr (.inr ⟨⟨kz,ko⟩,.inl ⟨L,(vr L).mpr ⟨k,kl⟩,s,sb,t,tc,kl,at',ps,sy⟩⟩)⟩)
  exact gh_local_fixed_of_query_hull Z real dc idx xr lim up sX ar seed
    hX hFX sub sH sAll hfn honto trC sc cReady cRoot closed

include Z in
/-- Compatibility with the earlier uncountable-cofinality entry. -/
theorem gh_local_fixed_of_lower_ready
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (seed : Seed (M := M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (_cf : ¬ M.IsCofinality J w β)
    {γ C : M.Domain} (γX : M.mem γ X) (cX : M.mem C X) (lev : Ja_d S γ C)
    (sc : M.mem S C) (cReady : GhReadyAt (M := M) S C sc)
    (cRoot : GhNativeRootDecoder (M := M) C x decode) :
    ∃ E, M.mem E X ∧ M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R :=
  gh_local_fixed_at_proper_ready Z real dc idx xr seed ar up sX ready γX cX lev sc cReady cRoot

include Z in
/-- The genuine carrier of an actual signed minimum is the first
Ready root for its own seed and the original root real. -/
theorem gh_fixed_min_native_first_root {E I P D : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (er : M.MemberSubset E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M := M) x f g B R → GhSignedReducible Z R I E B)
    (seed : Seed (M := M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (root : GhNativeRootDecoder (M := M) X x decode)
    (wf : Wc_map_d R P X D)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u D → Rd_entry_d b v D → (Rd_entry_d a b P ↔ M.mem u v))
    (literal : GhLiteralAnchors (M := M) w R f g D) :
    GhFirstRootAt (M := M) S x β := by
  have tr := ja_transitive_l S K₁ seed.transitive up.2
  refine ⟨⟨X,up,tr,⟨sX,ready⟩,root⟩,?_⟩
  intro γ gb ⟨C,lev,_,⟨sc,cReady⟩,cRoot⟩
  have γX := ((gh_native_jensen_ready_height Z up tr sX ready).2 γ).mp gb |>.1
  have cX := ja_mem_l S K₁ gb lev.2 up.2
  exact gh_fixed_min_excludes_local_solution Z real dc idx finite xr er least seed sX ready wf read edge literal
    (gh_local_fixed_at_proper_ready Z real dc idx xr seed ar up sX ready γX cX lev sc cReady cRoot)

include Z in
/-- For an actual signed minimum for the fixed test, the ordinal
height of its genuine Ready carrier has internal cofinality omega. -/
theorem gh_fixed_min_native_cof_omega {E I P D : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (er : M.MemberSubset E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M := M) x f g B R → GhSignedReducible Z R I E B)
    (seed : Seed (M := M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (root : GhNativeRootDecoder (M := M) X x decode)
    (wf : Wc_map_d R P X D)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u D → Rd_entry_d b v D → (Rd_entry_d a b P ↔ M.mem u v))
    (literal : GhLiteralAnchors (M := M) w R f g D) :
    M.IsCofinality J w β :=
  gh_first_root_cof_omega Z real dc seed
    (gh_fixed_min_native_first_root Z real dc idx finite xr er least seed ar up sX ready root wf read edge literal)

#print axioms gh_local_fixed_at_proper_ready
#print axioms gh_local_fixed_of_lower_ready
#print axioms gh_fixed_min_native_first_root
#print axioms gh_fixed_min_native_cof_omega
end UltimateL.Intro.RankMarker
