import UltimateL_WoodinGHSlidingStock
import UltimateL_WoodinGHLocalFixedHighCof
import UltimateL_WoodinGHNestedReady
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

local_alias "K₁" => ZF.models_kpi_l Z

include Z in
set_option maxHeartbeats 760000 in
/-- Every finite fragment is available at an actual proper stage.
Start with *any* real chart carried by the higher model; neither
readiness nor the fixed root is needed on the lower stage. -/
theorem gh_sliding_level {γ Init : M.Domain} {Φ : Lr_family}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M:=M) S X sX)
    (γX : M.mem γ X) (cX : M.mem C X) (lev : Ja_d S γ C)
    (sc : M.mem S C) (pos : ∃ v, M.mem v γ) (crud : Rd_closed_d C)
    (initX : M.mem Init X) (initF : M.IsSetFunctionFromTo J Init R C)
    (cat : GhSlideCatalog X D Φ) :
    ∃ H F, M.mem H X ∧ M.mem F X ∧ M.MemberSubset H C ∧ M.IsSetFunctionFromTo J F R H ∧
      M.IsSetSurjectiveOnto J F R H ∧ GhSlideClosed D C H ∧
      ∀ r y, Rd_entry_d r y Init → M.mem y H := by
  have trS := seed.transitive
  have trX := ja_transitive_l S K₁ trS up.2
  have trC := ja_transitive_l S K₁ trS lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z up trX sX ready
  have wb := gh_native_ready_above_omega Z real seed up trX sX ready
  have cross := limit_cross_values_of_native Z lim.1 trX sX (fun i h => ((ord i).mp h).1) ready.2.1
  have rS : M.mem R S := by
    obtain ⟨p,pa,_,ps,_⟩ := seed
    exact trS p ps R ((pa R).mpr (.inr rfl))
  have rX := trX S sX R rS
  have xrud := plain_jensen_limit_rud Z lim up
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
  obtain ⟨B,T,Vt,bX,tX,vX,product,vr,stock⟩ := gh_sliding_stock Z Φ real idx empty zw os ow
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
  have fnG i G (h : Rd_entry_d i G Q) := (space G).mp (qf.output_mem_of_pairMember h)
  have act i j G G' (succ : M.SuccessorOf j i) (ig : Rd_entry_d i G Q) (jg : Rd_entry_d j G' Q) :=
    (gh_hull_step_denote Z w R C f g z o S T Vt B G G' (fun _ => Init)).mp (run i j G G' succ ig jg)
  have closed := gh_sliding_closed_of_run Z real.1 sc sub cX trC qf hit cat stock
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
  exact ⟨H,F,hX,hFX,sub,hfn,honto,closed,fun r y ry =>
    (hit y).mpr ⟨z,zw,Init,zero,r,initF.input_mem_of_pairMember ry,ry⟩⟩

#print axioms gh_sliding_level
end UltimateL.Intro.RankMarker
