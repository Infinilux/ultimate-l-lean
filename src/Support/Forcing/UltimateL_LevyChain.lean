import UltimateL_LevyCollapse
import YesMetaZFC.SetTheory.Pmax.Prep.LevyChainCond

/-! # Cardinal bound for the finite Lévy collapse in §3.7

A finite condition is a countable condition at the larger coordinate
ω₁. Although the inclusion is not a complete embedding, any common
countable extension of two finite graphs gives a common *finite*
extension by taking their union. This is enough to import the
δ-chain condition, not any closure property of the larger poset.
-/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} (hw : M.IsOmega w) (l : Levy Z w δ K P U)

include hw l

theorem finite_in_countable {κ B R : M.Domain} (hk : M.IsHartogsNumber I κ w)
    (wk : M.mem w κ) (big : Lcoll_d I w κ δ B R) :
    M.MemberSubset P B := by
  intro p hp
  obtain ⟨fn,values⟩ := (l.conditions p).mp hp
  refine (big.1 p).mpr ⟨fn.1.1,?_,ZF.finite_countable_l I Z hw fn.2⟩
  rintro u y ⟨v,code,mem⟩
  obtain ⟨a,ha,n,hn,pair,hy⟩ := values u y
    ⟨v,(prep_kpair_iff_l Z.1 I _ _ _).mp code,mem⟩
  exact ⟨a,n,pair,ha,hk.1.transitive _ wk _ hn,hy⟩

theorem compatible_of_agree {p q : M.Domain} (hp : M.mem p P) (hq : M.mem q P)
    (agree : Agree_d I p q) : Cmp_d M P U P p q := by
  obtain ⟨fp,vp⟩ := (l.conditions p).mp hp
  obtain ⟨fq,vq⟩ := (l.conditions q).mp hq
  obtainₛ r, hr := ⟪p ∪ q⟫
  obtain ⟨t,ft,pt,qt⟩ := ZF.fn_union_l I Z hw fp fq agree
  have rr : M.mem r P := by
    refine (l.conditions r).mpr ⟨⟨pfn_subset_l I ft.1 ?_,
      ZF.finite_union_l I Z hw fp.2 fq.2 hr⟩,?_⟩
    · exact fun x hx => ((hr x).mp hx).elim (pt x) (qt x)
    · rintro x y ⟨a,pair,m⟩
      exact ((hr a).mp m).elim (fun e => vp _ _ ⟨a,pair,e⟩) (fun e => vq _ _ ⟨a,pair,e⟩)
  exact ⟨r,⟨rr,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ rr),
    (l.order r p).mpr ⟨rr,hp,fun a m => (hr a).mpr (.inl m)⟩⟩,
    (l.order r q).mpr ⟨rr,hq,fun a m => (hr a).mpr (.inr m)⟩⟩

theorem lifts_antichain {κ B R A : M.Domain} (hk : M.IsHartogsNumber I κ w)
    (wk : M.mem w κ) (big : Lcoll_d I w κ δ B R) (anti : Antichain_d M P U P A) :
    Antichain_d M B R B A := by
  have sub := finite_in_countable C hw l hk wk big
  refine ⟨fun p hp => ⟨sub p (anti.1 _ hp).1,fun eq =>
    KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ sub p (anti.1 _ hp).1)⟩,?_⟩
  rintro p q hp hq ⟨r,⟨hr,_,rp⟩,rq⟩
  apply anti.2 p q hp hq
  apply compatible_of_agree C hw l (anti.1 _ hp).1 (anti.1 _ hq).1
  rintro x y z ⟨u,code,mem⟩ ⟨v,code',mem'⟩
  exact ((big.1 r).mp hr).1.2 x y z ⟨u,code,((big.2.2 r p).mp rp).2.2 _ mem⟩
    ⟨v,code',((big.2.2 r q).mp rq).2.2 _ mem'⟩

/-- The set of finite conditions is included in Vδ and has size at
most δ, and every antichain has size strictly less than δ. -/
theorem bounds {V : M.Domain} (wd : Woodin_d I δ) (rank : V_d I δ V) :
    M.MemberSubset P V ∧ M.CardinalLessOrEqual I P δ ∧
    ∀ A, Antichain_d M P U P A → M.CardinalLess I A δ := by
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I w
  obtain ⟨wd',reg,strong,_,wk,kd⟩ := woodin_inaccessible_above_omega1_l C hw hκ wd
  obtain ⟨B,R,big⟩ := lcoll_on_exists_l Z w κ δ
  obtain ⟨sub,iso⟩ := lcoll_v_eta_equinum_l C hw wd' hκ kd reg strong rank big
  have incl := finite_in_countable C hw l hκ wk big
  refine ⟨fun p hp => sub p (incl p hp),?_,fun _ anti =>
    lcoll_eta_cc_l C hw wd' hκ kd reg strong rank big (lifts_antichain C hw l hκ wk big anti)⟩
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I incl
  obtain ⟨a,ha⟩ := iso
  exact ZF.exists_compositionInjection Z I hf ha.1

omit hw in
/-- At any bounded height the entire carrier is an element of the checked
limit rank. This is stronger than bounding each condition individually. -/
theorem carrier_mem_rank {η V : M.Domain} (rank : V_d I η V) (lim : M.IsLimitOrdinal η)
    (dη : M.mem δ η) (wη : M.mem w η) : M.mem P V := by
  have zf := Z
  have dV := ZF.v_ordinal_mem_l I Z rank dη
  have wV := ZF.v_ordinal_mem_l I Z rank wη
  have kV := ZF.v_product_mem_l I Z rank lim dV wV l.positions
  obtainₛ X, prod := ⟪K × δ⟫ using I
  obtainₛ Y, pow := ⟪𝒫(X)⟫
  have yV := v_power_mem_l I rank lim (ZF.v_product_mem_l I Z rank lim kV dV prod) pow
  apply v_subset_mem_l I rank yV
  intro p hp
  have fn := ((l.conditions p).mp hp).1
  apply (pow p).mpr
  intro a ha
  obtain ⟨x,y,xy⟩ := fn.1.1.1 a ha
  obtain ⟨hx,hy⟩ := fn.1.2 x y ⟨a,xy,ha⟩
  exact (prod a).mpr ⟨x,hx,y,hy,xy⟩

#print axioms carrier_mem_rank

end UltimateL.Sealing.Levy
