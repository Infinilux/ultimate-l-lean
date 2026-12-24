import UltimateL_WoodinGHNormNativeNames
import UltimateL_WoodinGHLocalHullClosure
import UltimateL_WoodinGHLocalHullRange
import UltimateL_WoodinGHLocalHullSetup
import UltimateL_WoodinGHLocalHullStep

/-! Ambient choiceless finite-fragment hulls. Use the ordinal-word
buckets in the true relative Jensen name chart, then iterate the unique
real-addressed response operation through the model's omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

include Z in
theorem gh_norm_query_replay {n : Nat} (op : BinarySchema n) (ρ : Env M n)
    {w z R C a : M.Domain} (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x z)
    (af : M.IsSetFunctionFromTo J a R C)
    (total : ∀ F, M.IsSetFunctionFromTo J F R C →
      ∃ G, M.IsSetFunctionFromTo J G R C ∧ op.denote ρ F G ∧
        ∀ G', op.denote ρ F G' → G = G') :
    ∃ Q V, (∀ F, M.mem F V ↔ M.IsSetFunctionFromTo J F R C) ∧
      M.IsSetFunctionFromTo J Q w V ∧ Rd_entry_d z a Q ∧
      ∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q →
        op.denote ρ F G := by
  obtain ⟨V,space⟩ := ZF.exists_functionSpace Z J R C
  have all F (fV : M.mem F V) : ∃ G, op.denote ρ F G := by
    obtain ⟨G,_,yes,_⟩ := total F ((space F).mp fV)
    exact ⟨G,yes⟩
  have unique F (fV : M.mem F V) G G' (g : op.denote ρ F G)
      (g' : op.denote ρ F G') : G = G' := by
    obtain ⟨H,_,_,u⟩ := total F ((space F).mp fV)
    exact (u G g).symm.trans (u G' g')
  have dst F G (fV : M.mem F V) (good : op.denote ρ F G) : M.mem G V := by
    obtain ⟨H,hf,_,u⟩ := total F ((space F).mp fV)
    exact u G good ▸ (space H).mpr hf
  obtain ⟨D,df,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J op ρ all unique
    (target := V) dst
  obtain ⟨Q,qf,qz,run⟩ := ZFC.iterate_l J Z hw df ((space a).mpr af)
  exact ⟨Q,V,space,qf,qz z empty,fun i j F G s a' b' =>
    ((read F G).mp (run i j F G s a' b')).2⟩

include Z in
set_option maxHeartbeats 2800000 in
theorem gh_norm_real_named_finite_hull {w R f g S C γ FS Init : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (gen : ∀ x, La_d S x) (trS : M.TransitiveSet S)
    (limC : M.IsLimitOrdinal γ) (lev : Ja_d S γ C) (sc : M.mem S C)
    (fs : M.IsSetFunctionFromTo J FS R S) (onto : M.IsSetSurjectiveOnto J FS R S)
    (initF : M.IsSetFunctionFromTo J Init R C) (initS : ∃ r, M.mem r R ∧ Rd_entry_d r S Init)
    (Φ : Lr_family) :
    ∃ H F, ∃ sub : M.MemberSubset H C, ∃ sH : M.mem S H,
      M.IsSetFunctionFromTo J F R H ∧ M.IsSetSurjectiveOnto J F R H ∧
      (∀ r y, M.mem r R → Rd_entry_d r y Init → M.mem y H) ∧
      GhHullQueries sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩ Φ := by
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨o,os,ow⟩ := real.1.1.2 z zw
  have zo : z ≠ o := fun e => empty _ (e.symm ▸ (show M.mem z o from os.predecessor_mem))
  have pos := limC.2.1
  have tc := ja_transitive_l S P₀ trS lev.2
  have crud := plain_jensen_limit_rud Z limC lev
  have pairC : ∀ a, M.mem a C → ∀ b, M.mem b C → ∃ p, M.mem p C ∧ KPair_d M p a b := by
    intro a ac b bc
    obtain ⟨p,pa⟩ := J.total a b
    exact ⟨p,crud .opair a b a ac bc ac p (rd_opair_value_l Z.1 pa),pa⟩
  obtain ⟨β,X,P,L,Chart,PR,lim,up,cX,rX,pX,lX,chX,prX,_,order,covers,single⟩ :=
    gh_norm_ambient_native_chart Z real idx gen trS pos lev fs onto
  have tx := ja_transitive_l S P₀ trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  obtain ⟨B,bX,product⟩ := gh_club_product Z rud cX rX
  obtain ⟨T,tX,stock⟩ := gh_local_skolem_stock Z ⟨⟨S,sc⟩⟩ Φ real.1 empty zw os ow
    lim trS up wX rX cX pX prX chX lX sc tc order single covers bX product
  obtain ⟨Vt,vX,vr⟩ := rud.exists_l K .range tX tX tX
  let v := gh_hull_step_params (M := M) w R C f g z o S T Vt B
  have vLocal : ∀ i, M.mem (v i) X := by
    refine Fin.cases wX ?_
    refine Fin.cases rX ?_
    refine Fin.cases cX ?_
    refine Fin.cases (tx R rX f ((real.2 f).mpr (fn0_function_l K idx.fst))) ?_
    refine Fin.cases (tx R rX g ((real.2 g).mpr (fn0_function_l K idx.snd))) ?_
    refine Fin.cases (tx w wX z zw) ?_
    refine Fin.cases (tx w wX o ow) ?_
    refine Fin.cases (tx C cX S sc) ?_
    refine Fin.cases tX ?_
    refine Fin.cases vX ?_
    exact Fin.cases bX (fun i => i.elim0)
  have tf i G (h : Rd_entry_d i G T) := (stock.2.1 i G h).2.2.2
  have total := gh_local_hull_step Z (fun _ => Init) real idx zw zo sc pairC stock.1 tf vr product lim trS up vLocal
  obtain ⟨Q,V,space,qf,zero,run⟩ := gh_norm_query_replay Z GhLocalHullStepSchema.toBinarySchema
    ⟨v,fun _ => Init⟩ real.1 empty initF (fun F af => by
      obtain ⟨G,gf,h,u,_⟩ := total F af
      exact ⟨G,gf,h,u⟩)
  obtain ⟨δ,Y,limY,upY,inside⟩ := gh_norm_enclosing_limit Z real.1 [C,R,Q] gen
  obtain ⟨H,F,_,_,sub,hfn,honto,hit⟩ := gh_local_hull_range Z real idx zw limY trS upY
    (inside R (by simp)) (inside C (by simp)) (inside Q (by simp)) qf (fun G => (space G).mp)
  have init y (h : ∃ r, M.mem r R ∧ Rd_entry_d r y Init) : M.mem y H :=
    (hit y).mpr ⟨z,zw,Init,zero,h⟩
  have sH := init S initS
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
      intro i j G G' succ ig jg k L' a b t s y kl ar br at' ps sy
      obtain ⟨kw,kz,ko,lf⟩ := stock.2.1 k L' kl
      have tc' := (fnG i G ig).output_mem_of_pairMember at'
      have yc := lf.output_mem_of_pairMember sy
      have sb := (product s).mpr ⟨t,tc',b,br,ps⟩
      obtain ⟨p,h,r,pr,hr,rr,outer,inner,digit⟩ := gh_local_hull_instruction Z real idx zw kw ar br
      refine ⟨r,rr,((act i j G G' succ ig jg).2 r rr y yc).mpr ?_⟩
      exact (gh_hull_act_iff Z ..).mpr ⟨p,pr,h,hr,a,ar,b,br,k,kw,outer,inner,digit,
        .inr (.inr ⟨⟨kz,ko⟩,.inl ⟨L',(vr L').mpr ⟨k,kl⟩,s,sb,t,tc',kl,at',ps,sy⟩⟩)⟩)
  exact ⟨H,F,sub,sH,hfn,honto,fun r y rr ry => init y ⟨r,rr,ry⟩,closed⟩

#print axioms gh_norm_query_replay
#print axioms gh_norm_real_named_finite_hull
end UltimateL.Intro.RankMarker
