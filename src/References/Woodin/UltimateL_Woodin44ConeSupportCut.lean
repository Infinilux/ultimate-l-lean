import UltimateL_Woodin44SupportMenu
import UltimateL_Woodin44FiniteConeRanks
/-! Reachable levels of one actual cone are read from its native
finite-word support. Every finite last level measures the genuine
rank and unbounded live levels give rank at least internal ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate ConeLive / coneLive_m (w P y k) in M :=
  ⟪∃ s ∈ P, fn0_sat_l(k,w,s) ∧ (∀ p ∈ s, p ∈ y)⟫

theorem coneLive_delta {b} (w P y k : Term b) : (coneLive_m w P y k).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.mem ..)))

private theorem prefix_read {s y i v : M.Domain} (sy : M.MemberSubset s y)
    (iv : Rd_entry_d i v s) : Rd_entry_d i v y :=
  iv.elim fun p h => ⟨p,h.1,sy p h.2⟩

/-- At a common genuine digit prefix, being in the literal negative
section is equivalent to projecting exactly to the digit word. -/
theorem cone_match_iff_left {k w Q h s y : M.Domain}
    (yf : Fn0_d w w y) (hf : Fn0_d k Q h) (sf : Fn0_d k w s) (sy : M.MemberSubset s y) :
    Mh_match_d k w Q y h ↔ M.IsLeftFunctionProjection J s h k w := by
  constructor
  · intro hit
    refine ⟨fn0_function_l K sf,fun i v => ⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨p,_,ip,_,_,t,_,pv⟩ := hit i (sf.bound_l iv).1 v (sf.bound_l iv).2 (prefix_read sy iv)
      exact ⟨p,t,ip,pv⟩
    · rintro ⟨p,t,ip,pv⟩
      obtain ⟨v',vw,iv'⟩ := sf.2.1 i (hf.bound_l ip).1
      obtain ⟨q,_,iq,_,_,u,_,qv⟩ := hit i (hf.bound_l ip).1 v' vw (prefix_read sy iv')
      obtain rfl := (fn0_function_l K hf).1.2 _ _ _ ip iq
      exact (J.injective qv pv).1 ▸ iv'
  · intro left i ik v vw iv
    obtain ⟨v',_,iv'⟩ := sf.2.1 i ik
    have ivs := (fn0_function_l K yf).1.2 i v' v (prefix_read sy iv') iv ▸ iv'
    obtain ⟨p,t,ip,pv⟩ := (left.2 i v).mp ivs
    obtain ⟨u,up,tu⟩ := (kpair_union_l M pv t).mpr (.inr rfl)
    exact ⟨p,(hf.bound_l ip).2,ip,u,up,t,tu,pv⟩

theorem cone_live_true_level {w Q K₀ y a S P C k : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w S) (yf : Fn0_d w w y) (kw : M.mem k w)
    (code : ConeWords Z w Q K₀ S a P)
    (sec : Mh_section_d w Q K₀ y C) :
    ConeLive w P y k ↔ ∃ h, M.mem h C ∧ Fn0_d k Q h ∧ M.MemberSubset a h := by
  constructor
  · rintro ⟨s,sp,sf,sy⟩
    obtain ⟨_,l,_,h,hk,hf,ah,left⟩ := (code s).mp sp
    have kl := sf.domain_eq_l Z.1 (fn0_of_function_l K left.1)
    subst l
    exact ⟨h,(sec.2 h hk).mpr ⟨k,kw,hf,(cone_match_iff_left Z yf hf sf sy).mpr left⟩,hf,ah⟩
  · rintro ⟨h,hc,hf,ah⟩
    obtain ⟨l,_,lf,match'⟩ := (sec.2 _ (sec.1 _ hc)).mp hc
    have kl := hf.domain_eq_l Z.1 lf
    subst l
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) kw
    have sy := (ds_restrict_iff_l J sf (fn0_function_l K yf).1).mp sr
    have sf' := fn0_of_function_l K sf
    exact ⟨s,(code s).mpr ⟨(space s).mpr ⟨k,kw,sf⟩,k,kw,h,sec.1 _ hc,hf,ah,
      (cone_match_iff_left Z yf hf sf' sy).mp match'⟩,sf',sy⟩

theorem cone_live_actual_branch {w Q H T R E K₀ y a S P C m : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w w S) (sQ : Fseq_space_d J w Q H)
    (yf : Fn0_d w w y) (mw : M.mem m w) (code : ConeWords Z w Q K₀ S a P)
    (core : GhActualLeftCore Z w Q H T R E K₀) (sec : Mh_section_d w Q K₀ y C)
    (live : ConeLive w P y m) : ∃ b, M.IsSetFunctionFromTo J b w Q ∧ M.MemberSubset a b ∧
      ∀ t k, M.mem k w → (k=m ∨ M.mem k m) → Fn0_d k Q t → M.MemberSubset t b → M.mem t C := by
  obtain ⟨h,hc,hf,ah⟩ := (cone_live_true_level Z hw words yf mw code sec).mp live
  obtain ⟨_,x,b,xr,xe,lb,hb⟩ := (core h).mp (sec.1 _ hc)
  have tr : Tree_d H K₀ := by
    refine ⟨fun p hp => ((core p).mp hp).1,?_⟩
    intro p hp t th tp
    obtain ⟨_,u,b',ur,ue,l',pb⟩ := (core p).mp hp
    exact (core t).mpr ⟨th,u,b',ur,ue,l',fun v vt => pb v (tp v vt)⟩
  refine ⟨b,lb.1.1,(fun t ta => hb t (ah t ta)),?_⟩
  intro t k kw km tf tb
  have sub : M.MemberSubset t h := ds_prefix_mono_l J (fn0_function_l K tf) (fn0_function_l K hf).1
    ((ds_restrict_iff_l J (fn0_function_l K tf) lb.1.1.1).mpr tb)
    ((ds_restrict_iff_l J (fn0_function_l K hf) lb.1.1.1).mpr hb)
    (fun v vk => km.elim (fun g => g ▸ vk) (fun lt => ((hw.isOrdinal K).mem mw).transitive k lt v vk))
  exact (sec.tree_l Z sQ tr).2 h hc t ((sQ t).mpr ⟨k,kw,fn0_function_l K tf⟩) sub

theorem cone_support_finite_rank {w Q H T R E K₀ y a S P n m d α G : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w w S) (sQ : Fseq_space_d J w Q H)
    (yf : Fn0_d w w y) (nw : M.mem n w) (mw : M.mem m w) (nm : n=m ∨ M.mem n m)
    (code : ConeWords Z w Q K₀ S a P) (core : GhActualLeftCore Z w Q H T R E K₀)
    (height : SectionHeight Z w Q K₀ y G) (word : Fn0_d n Q a) (aα : Rd_entry_d a α G)
    (live : ConeLive w P y m) (last : ∀ k, M.mem k w → ConeLive w P y k → k=m ∨ M.mem k m)
    (dw : M.mem d w) (add : M.IsOrdinalAddition J m n d) : α=d := by
  obtain ⟨C,U,sec,edge,wr⟩ := height
  have cap t (tc : M.mem t C) (at' : M.MemberSubset a t) : ∃ k, M.mem k w ∧ Fn0_d k Q t ∧ (k=m ∨ M.mem k m) := by
    obtain ⟨k,kw,tf,_⟩ := (sec.2 _ (sec.1 _ tc)).mp tc
    exact Exists.intro k (And.intro kw ⟨tf,last k kw
      ((cone_live_true_level Z hw words yf kw code sec).mpr ⟨t,tc,tf,at'⟩)⟩)
  have upper := finite_section_rank_upper_cone Z hw sQ (fun h hc => ((core h).mp (sec.1 h hc)).1)
    edge wr mw cap nw word dw add aα
  obtain ⟨b,bf,ab,through⟩ := cone_live_actual_branch Z hw words sQ yf mw code core sec live
  have lower := finite_section_rank_lower Z hw edge wr mw bf through nw nm word ab dw add aα
  exact upper.elim id fun lt => lower.elim Eq.symm (fun gt =>
    (KP.mem_irrefl_d K α ((wr.2.2 a α aα).1.transitive d gt α lt)).elim)

theorem cone_support_unbounded_rank {w Q H T R E K₀ y a S P n α G : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w w S) (sQ : Fseq_space_d J w Q H)
    (yf : Fn0_d w w y) (nw : M.mem n w) (code : ConeWords Z w Q K₀ S a P)
    (core : GhActualLeftCore Z w Q H T R E K₀) (height : SectionHeight Z w Q K₀ y G)
    (word : Fn0_d n Q a) (aα : Rd_entry_d a α G)
    (all : ∀ m, M.mem m w → (n=m ∨ M.mem n m) → ConeLive w P y m) :
    w=α ∨ M.mem w α := by
  obtain ⟨C,U,sec,edge,wr⟩ := height
  apply unbounded_section_cone_rank Z hw edge wr nw word aα
  exact fun m mw nm => cone_live_actual_branch Z hw words sQ yf mw code core sec (all m mw nm)

#print axioms cone_live_true_level
#print axioms cone_live_actual_branch
#print axioms cone_support_finite_rank
#print axioms cone_support_unbounded_rank
end UltimateL.Intro.RankMarker