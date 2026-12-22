import UltimateL_PrelimRejection
import YesMetaZFC.SetTheory.Stationary.FullExtensionData

/-!
# Internal transfer of atomic forcing

External well-foundedness is unnecessary when the full inclusion also
contains every subset of every set in its domain. For a rank segment
this is automatic. Restrict an equality bisimulation to the triples on
a common support; the resulting certificate is a subset of a set in
the smaller model. Similarly, trim arbitrary name supports by a
transitive set that already contains the name.
-/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

def SubsetLift (M N : Structure) (e : M.Domain → N.Domain) : Prop :=
  ∀ x y, N.MemberSubset y (e x) → ∃ t, e t = y

theorem rank_subsetLift {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {α V}
    (rank : V_d I α V) (ne : Nonempty {x // M.mem x V}) :
    SubsetLift (rt_model_l V ne) M Subtype.val :=
  fun x y h => ⟨⟨y,v_subset_mem_l I rank x.property h⟩,rfl⟩

variable (Z : M.Models ZF) (Y : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (sub : SubsetLift M N e)
    {B S R X F z p s t : M.Domain}

include Z Y ei ef sub

theorem internal_name (hs : Name_d N (e B) (e s)) : Name_d M B s := by
  obtain ⟨S,h,ss⟩ := hs
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_,V,r,sv⟩ := ZF.v_cover_l I Z s
  have tr := image_transitive_l e ef (v_transitive_l I r)
  obtain ⟨A,ha⟩ := sp_inter_exists_l (ZF.modelsKP Y) (e V) S
  obtain ⟨T,rfl⟩ := sub V A (fun x hx => ((ha x).mp hx).2)
  refine ⟨T,(image_member_l e ei ef).mp ((ha _).mpr
    ⟨h,(image_member_l e ei ef).mpr sv⟩),(image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mpr ?_⟩
  intro t ht q hq
  obtain ⟨tS,tV⟩ := (ha t).mp ht
  obtain ⟨u,b,pair,uS,bB⟩ := ss t tS q hq
  exact ⟨u,b,pair,(ha u).mpr ⟨uS,(rd_entry_transitive_l tr tV ⟨q,pair,hq⟩).1⟩,bB⟩

omit Z Y ei sub in
theorem raise_rel (h : Rel_d M F p s t) : Rel_d N (e F) (e p) (e s) (e t) := by
  obtain ⟨q,⟨a,st,pa⟩,qF⟩ := h
  exact ⟨e q,⟨e a,image_kpair_l e ef st,image_kpair_l e ef pa⟩,
    (ef F _).mpr ⟨q,qF,rfl⟩⟩

omit sub in
theorem lower_rel (h : Rel_d N (e F) (e p) (e s) (e t)) : Rel_d M F p s t := by
  obtain ⟨q,⟨a,st,pa⟩,qF⟩ := h
  obtain ⟨r,rF,rfl⟩ := (ef F _).mp qF
  obtain ⟨w,d,wd,eq,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) Y.1 e ei ef pa
  obtain ⟨x,y,xy,ex,ey⟩ := image_kpair_pull_l (ZF.modelsKP Z) Y.1 e ei ef st
  obtain rfl := ei eq
  obtain rfl := ei ex
  obtain rfl := ei ey
  exact ⟨r,⟨d,xy,wd⟩,rF⟩

omit sub in
theorem lower_match (k : Bool) (h : Match_d N k (e B) (e R) (e z) (e F) (e p) (e s) (e t)) :
    Match_d M k B R z F p s t := by
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) Y.1
  intro a b ab q hq qb
  obtain ⟨w,x,y,wq,xy,wy,hit⟩ := h (e a) (e b) ((ent _ _ _).mp ab) (e q)
    ((full_below Z Y e ei ef).mp hq) ((ent _ _ _).mp qb)
  obtain ⟨u,_,rfl⟩ := (ef B w).mp wq.1
  obtain ⟨v,c,vc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) Y.1 e ei ef xy
  refine ⟨u,v,c,(full_below Z Y e ei ef).mpr wq,vc,(ent _ _ _).mpr wy,?_⟩
  cases k <;> exact lower_rel Z Y e ei ef hit

omit ei sub in
theorem raise_triples (h : Triple_carrier_d M B S X) :
    Triple_carrier_d N (e B) (e S) (e X) := by
  intro q
  constructor
  · intro hq
    obtain ⟨r,hr,rfl⟩ := (ef X _).mp hq
    obtain ⟨p,s,t,hp,hs,ht,a,st,pa⟩ := (h _).mp hr
    exact ⟨e p,e s,e t,(ef B _).mpr ⟨p,hp,rfl⟩,(ef S _).mpr ⟨s,hs,rfl⟩,
      (ef S _).mpr ⟨t,ht,rfl⟩,e a,image_kpair_l e ef st,image_kpair_l e ef pa⟩
  · rintro ⟨p,s,t,hp,hs,ht,a,st,pa⟩
    obtain ⟨p,hp',rfl⟩ := (ef B _).mp hp
    obtain ⟨s,hs',rfl⟩ := (ef S _).mp hs
    obtain ⟨t,ht',rfl⟩ := (ef S _).mp ht
    obtain ⟨r,u,su,pu⟩ := triple_exists_l M Z.1 (KP.exists_pair (ZF.modelsKP Z)) p s t
    obtain rfl := kpair_unique_l N Y.1 st (image_kpair_l e ef su)
    exact (ef X _).mpr ⟨r,(h r).mpr ⟨p,s,t,hp',hs',ht',u,su,pu⟩,
      kpair_unique_l N Y.1 (image_kpair_l e ef pu) pa⟩

/-- The equality certificate in the larger model can be trimmed to an
actual small set of triples. No induction on names in the metatheory. -/
theorem internal_eq (hs : Name_d M B s) (ht : Name_d M B t) :
    Eq_force_d M B R z p s t ↔ Eq_force_d N (e B) (e R) (e z) (e p) (e s) (e t) := by
  refine ⟨image_eq_force_l (ZF.modelsKP Z) Y.1 e ei ef,?_⟩
  rintro ⟨hp,F,bisim,q,tag,qF⟩
  let K := ZF.modelsKP Z
  obtain ⟨S,ss,ts,supp⟩ := name_support_l M (KP.exists_pair K) (KP.exists_union K) hs ht
  obtain ⟨X,hx⟩ := triple_carrier_l M K B S
  have hxe := raise_triples Z Y e ef hx
  obtain ⟨G,cut,good⟩ := bisim_restrict_l N (ZF.modelsKP Y)
    ((image_supp_l K Y.1 e ei ef).mp supp) hxe bisim
  obtain ⟨W,rfl⟩ := sub X G (fun y hy => ((cut y).mp hy).2)
  have qX := (hxe q).mpr ⟨_,_,_,hp,(image_member_l e ei ef).mpr ss,
    (image_member_l e ei ef).mpr ts,tag⟩
  refine ⟨(image_member_l e ei ef).mp hp,W,?_,lower_rel Z Y e ei ef
    ⟨q,tag,(cut q).mpr ⟨qF,qX⟩⟩⟩
  intro a b c h
  have step := good _ _ _ (raise_rel e ef h)
  exact ⟨lower_match Z Y e ei ef false step.1,lower_match Z Y e ei ef true step.2⟩

theorem internal_mem
    (hs : Name_d M B s) (ht : Name_d M B t) :
    Mem_force_d M B R z p s t ↔
      Mem_force_d N (e B) (e R) (e z) (e p) (e s) (e t) := by
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) Y.1
  constructor
  · rintro ⟨hp,f⟩
    refine ⟨(image_member_l e ei ef).mpr hp,?_⟩
    intro y hy
    obtain ⟨q,_,rfl⟩ := (ef B y).mp hy.1
    obtain ⟨r,a,b,hr,ab,rb,force⟩ := f q ((full_below Z Y e ei ef).mpr hy)
    exact ⟨e r,e a,e b,(full_below Z Y e ei ef).mp hr,(ent _ _ _).mp ab,
      (ent _ _ _).mp rb,image_eq_force_l (ZF.modelsKP Z) Y.1 e ei ef force⟩
  · rintro ⟨hp,f⟩
    refine ⟨(image_member_l e ei ef).mp hp,?_⟩
    intro q hq
    obtain ⟨w,x,y,wq,xy,wy,force⟩ := f (e q) ((full_below Z Y e ei ef).mp hq)
    obtain ⟨u,_,rfl⟩ := (ef B w).mp wq.1
    obtain ⟨v,c,vc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) Y.1 e ei ef xy
    exact ⟨u,v,c,(full_below Z Y e ei ef).mpr wq,vc,(ent _ _ _).mpr wy,
      (internal_eq Z Y e ei ef sub hs (name_entry_l M ht vc).1).mpr force⟩

end UltimateL.Prelim
