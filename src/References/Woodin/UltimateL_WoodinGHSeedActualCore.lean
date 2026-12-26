import UltimateL_WoodinGHSeedIncidentPresentation
import UltimateL_WoodinGHSeedFiniteExact
import UltimateL_WoodinGHSeedActualSource

/-! A finite seed frame is presented as an exact total native graph;
this permits application of the entire unordered-pair adjunction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2300000 in
theorem gh_actual_presented_seed_native_carrier {w R θ f g A S T V G : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (trT : M.TransitiveSet T) (trV : M.TransitiveSet V)
    (st : M.mem S T) (tv : M.MemberSubset T V) (vt : M.mem T V)
    (gf : M.IsSetFunctionFromTo J G R V) (go : M.IsSetSurjectiveOnto J G R V) :
    ∃ W, GhNativeCarrier Z w R θ f g W ∧ M.mem S W ∧
      M.MemberSubset R W ∧ M.MemberSubset W T := by
  have rt' : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨B,L,P,U,H,bp,_,bc,bread,labels,ends,ru,ut,_,base,be,anchor,C,t,lab,old⟩ :=
    gh_presented_real_base_in_layer_spec Z real ad dc th idx trT (trT R rt')
  obtain ⟨p,pr,ps,as',rs,_,W,_,shape⟩ := gh_seed_fin_extension Z ar seed base.transitive ru
  let vals : Fin 4 → M.Domain := fun j => [A,R,p,S].get j
  have valT j : M.mem (vals j) T :=
    Fin.cases (trT S st A as') (Fin.cases (trT S st R rs)
      (Fin.cases (trT S st p ps) (Fin.cases st (fun k => k.elim0)))) j
  have wt : M.MemberSubset W T := by
    intro x xw
    rcases (shape x).mp xw with xu|⟨j,rfl⟩
    · exact ut x xu
    · exact valT j
  obtain ⟨F,ff,fo,up,exclusive,q,qr,qn,newExclusive⟩ :=
    gh_seed_exclusive_names Z real idx labels (fn0_function_l K base.function) base.onto gf go
      vals shape (fun a aw => tv a (wt a aw)) vt (fun tw => KP.mem_irrefl_d K T (wt T tw))
  obtain ⟨E,Q,_,_,read,edge,source⟩ := gh_forward_code Z real idx trV ff fo
  have sub : M.MemberSubset B E := by
    intro c cb
    obtain ⟨a,ar',b,br,pair⟩ := bc c cb
    have ab := (bread a b).mpr ⟨ar',br,c,pair,cb⟩
    have ⟨al,bl⟩ := ends a b ab
    obtain ⟨x,_,ax⟩ := base.function.2.1 a al
    obtain ⟨y,_,by'⟩ := base.function.2.1 b bl
    exact (gh_native_pair_truth Z real idx ar' br pair read).mp
      ((edge a b x y (up a x ax) (up b y by')).mpr ((be a b x y ax by').mp ab))
  obtain ⟨D,dp,_,_,⟨W',L',Q',G,wf,lr,rd,edg,ex,ret,val⟩,_⟩ :=
    gh_presented_protected_seed_extension_exact Z real ad dc th
      idx lab ar seed pr pre bp source base (fun a al => (labels a al).1) ru
      read bread ends sub edge be up exclusive q qr qn newExclusive
      (fun j a => old (vals j) (trT _ (valT j)) a)
  have sw : M.mem S W' := (val S).mpr (.inr ⟨3,rfl⟩)
  have native := gh_incident_core_totalized Z real ad dc th idx dp wf lr rd edg ex
    ⟨S,sw,p,ps⟩ (fun a x ar' pair => ret x a (anchor a x ar' pair))
  refine ⟨W',native,sw,fun x xr => (val x).mpr (.inl (ru x xr)),?_⟩
  intro z zw
  rcases (val z).mp zw with zu|⟨j,rfl⟩
  · exact ut z zu
  · exact valT j

#print axioms gh_actual_presented_seed_native_carrier
end UltimateL.Intro.RankMarker
