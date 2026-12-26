import UltimateL_WoodinGHSeedExclusiveNames

/-! A presented seed and all real values can be protected together in an
actual source, without assuming exclusivity of the source's naming. This
does not transport `GhReadyAt` or root decoding to its monotone slices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- This interface deliberately separates an ambient source's grounding
from the existence of a bounded, presented protection block. -/
structure GhActualSeedProtection (w R θ f g A S V E D : M.Domain) : Prop where
  presented : GhPresented Z w R θ D
  included : M.MemberSubset D E
  codeSpec : M.MemberSubset E R
  retains : ∃ p Q F, ∃ q : Fin 4 → M.Domain,
    Pair_d M p A R ∧ Wc_map_d R Q V F ∧
    (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b Q ↔ M.mem x y)) ∧
    (∀ i, M.mem (q i) R ∧ Rd_entry_d (q i) ([A,R,p,S].get i) F) ∧
    ∀ Y, M.MemberSubset D Y → M.MemberSubset Y E → ∃ Q' V' F', Wc_map_d R Q' V' F' ∧
      (∀ a b, Rd_entry_d a b Q' ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      (∀ i, Rd_entry_d (q i) ([A,R,p,S].get i) F') ∧
      M.mem S V' ∧ M.mem R V' ∧ M.MemberSubset R V'

set_option maxHeartbeats 2300000 in
theorem gh_actual_presented_seed_source_in_layers {w R θ f g A S T V G : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (trT : M.TransitiveSet T) (trV : M.TransitiveSet V)
    (st : M.mem S T) (tv : M.MemberSubset T V) (vt : M.mem T V)
    (gf : M.IsSetFunctionFromTo J G R V) (go : M.IsSetSurjectiveOnto J G R V) :
    ∃ E D, GhActualSeedProtection Z w R θ f g A S V E D := by
  have rt' : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨B,L,P,U,H,bp,_,bc,bread,labels,ends,ru,ut,_,base,be,_,C,t,lab,old⟩ :=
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
  obtain ⟨E,Q,er,_,read,edge,source⟩ := gh_forward_code Z real idx trV ff fo
  have sub : M.MemberSubset B E := by
    intro c cb
    obtain ⟨a,ar',b,br,pair⟩ := bc c cb
    have ab := (bread a b).mpr ⟨ar',br,c,pair,cb⟩
    have ⟨al,bl⟩ := ends a b ab
    obtain ⟨x,_,ax⟩ := base.function.2.1 a al
    obtain ⟨y,_,by'⟩ := base.function.2.1 b bl
    exact (gh_native_pair_truth Z real idx ar' br pair read).mp
      ((edge a b x y (up a x ax) (up b y by')).mpr ((be a b x y ax by').mp ab))
  obtain ⟨D,dp,_,de,slices⟩ := gh_presented_protected_seed_extension Z real ad dc th
    idx lab ar seed pr pre bp source base (fun a al => (labels a al).1) ru
    read bread sub edge be up exclusive q qr qn newExclusive
    (fun j a => old (vals j) (trT _ (valT j)) a)
  refine ⟨E,D,dp,de,er,p,Q,F,q,pr,source,read,edge,(fun j => ⟨qr j,qn j⟩),?_⟩
  intro Y dy ye
  obtain ⟨Q',V',F',wf,qread,keep⟩ := slices Y dy ye
  have sv : M.mem S V' := (wf.function.bound_l (keep 3)).2
  have rv : M.mem R V' := (wf.function.bound_l (keep 1)).2
  exact ⟨Q',V',F',wf,qread,keep,sv,rv,wf.transitive R rv⟩

set_option maxHeartbeats 1600000 in
/-- The upper model and exclusive source actually exist for this generator;
the seed remains in every intermediate monotone slice. `ready` and `point`
refer only to the original low layer T, never to the voted slice. -/
theorem gh_actual_jensen_presented_seed_source {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ β γ T V E D,
      M.mem β γ ∧ M.mem γ θ ∧ M.IsLimitOrdinal β ∧
      Ja_d (M := M) S β T ∧ Ja_d (M := M) S γ V ∧
      M.TransitiveSet T ∧ M.MemberSubset T V ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
      GhNativeRootDecoder (M := M) T x decode ∧
      GhActualSeedProtection Z w R θ f g A S V E D := by
  obtain ⟨β,γ,T,V,_,_,bg,gθ,lim,lo,hi,trT,trV,tv,⟨st,ready⟩,point,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  obtain ⟨G,gf,go⟩ := ja_below_theta_surjected_by_reals Z real th gθ ar seed hi
  obtain ⟨E,D,protect⟩ := gh_actual_presented_seed_source_in_layers Z real ad dc idx th ar seed pre
    trT trV st tv (ja_mem_l S (ZF.models_kpi_l Z) bg lo.2 hi.2) gf go
  exact ⟨β,γ,T,V,E,D,bg,gθ,lim,lo,hi,trT,tv,⟨st,ready⟩,point,protect⟩

#print axioms gh_actual_presented_seed_source_in_layers
#print axioms gh_actual_jensen_presented_seed_source
end UltimateL.Intro.RankMarker
