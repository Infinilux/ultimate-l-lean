import ColumnReadyOrdinalSeedBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate VpBoundedSeed / vp_bounded_seed_m (V P y S) in M satisfies vp_bounded_seed_read :=
  ⟪S∈V∧∃p∈V,pair0_sat_l(p,P,y)∧p∈S∧Formula.satisfies_isTransitive_iff(S)∧
    ∀B∈V,Formula.satisfies_isTransitive_iff(B)→p∈B→S⊆B⟫
theorem vp_bounded_seed_delta {n} (V P y S : Term n) : (vp_bounded_seed_m V P y S).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.conj (pair0_delta_l ..) (.conj (.mem ..)
    (.conj (.forallMem _ (.forallMem _ (.mem ..)))
      (.forallMem _ (.imp (.forallMem _ (.forallMem _ (.mem ..))) (.imp (.mem ..) (.atom ..))))))))

theorem vp_bounded_seed_iff {w κ l V P y S : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V)
    (ps : M.MemberSubset P κ) (yf : Fn0_d w w y) :
    VpBoundedSeed V P y S ↔ Seed (M:=M) P y S := by
  have small k (h : M.CardinalLessOrEqual I k κ) : M.CardinalLessOrEqual I k l := by
    obtain ⟨f,ff⟩ := h
    obtain ⟨g,gg⟩ := ZF.exists_inclusionInjection Z I (lc.1.transitive.memberSubset kl)
    exact ZF.exists_compositionInjection Z I ff gg
  constructor
  · rintro ⟨sv,p,pv,pair,sp,st,min⟩
    obtain ⟨T,t⟩ := seed_exists Z P y
    obtain ⟨p',pair',tc⟩ := t
    have eq : p'=p := Z.1.eq_of_same_members _ _ fun x=>(pair' x).trans (pair x).symm
    subst p'
    have tV := envelope T tc.1 (small T (vp_small_ordinal_real_seed Z hw kc ps yf ⟨p,pair,tc⟩).1)
    have e := Z.1.eq_of_same_members S T fun x=>
      ⟨min T tV tc.1 tc.2.1 x,tc.2.2 S st sp x⟩
    exact e.symm ▸ ⟨p,pair,tc⟩
  · intro seed
    have sV := envelope S seed.transitive (small S (vp_small_ordinal_real_seed Z hw kc ps yf seed).1)
    obtain ⟨p,pair,tc⟩ := seed
    exact ⟨sV,p,vt S sV p tc.2.1,pair,tc.2.1,tc.1,fun B _ bt pb=>tc.2.2 B bt pb⟩

noncomputable def vp_bounded_rel_member_m {n} (V P y a : Term n) : Formula 1 n :=
  .existsMem V (.conj (vp_bounded_seed_m V.weaken P.weaken y.weaken .newest)
    (vp_bounded_la_m V.weaken .newest a.weaken))

theorem vp_bounded_rel_member_delta {n} (V P y a : Term n) :
    (vp_bounded_rel_member_m V P y a).IsDelta0 :=
  .existsMem _ (.conj (vp_bounded_seed_delta ..) (vp_bounded_la_delta ..))

theorem vp_bounded_rel_member_closed {n} (V P y a : Term n)
    (vc : V.freeSupport=[]) (pc : P.freeSupport=[]) (yc : y.freeSupport=[]) (ac : a.freeSupport=[]) :
    (vp_bounded_rel_member_m V P y a).FreeClosed := by
  have vw := (Definitional.Term.freeSupport_weaken V).trans vc
  have pw := (Definitional.Term.freeSupport_weaken P).trans pc
  have yw := (Definitional.Term.freeSupport_weaken y).trans yc
  have aw := (Definitional.Term.freeSupport_weaken a).trans ac
  refine ⟨⟨rfl,vw⟩,?_,vp_bounded_la_closed _ _ _ vw rfl aw⟩
  exact vp_bounded_seed_m_freeClosed _ _ _ _ vw pw yw rfl

/-- Fixed finite bounded reader for membership in the actual
L(P,y), P an arbitrary ordinal packet below κ. The envelope is
the same V for every input real y and every κ-hereditary object a. -/
theorem vp_bounded_rel_member_sat {n} (ρ : Env M n) (V P y a : Term n)
    {w κ l C : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ) (lc : M.IsCardinal I l)
    (kl : M.mem κ l) (wl : M.mem w l)
    (vt : M.TransitiveSet (V.eval ρ))
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B (V.eval ρ))
    (ps : M.MemberSubset (P.eval ρ) κ) (yf : Fn0_d w w (y.eval ρ))
    (ct : M.TransitiveSet C) (ac : M.mem (a.eval ρ) C) (sz : M.CardinalLessOrEqual I C κ) :
    Formula.satisfies ρ (vp_bounded_rel_member_m V P y a) ↔
      ∃S,Seed (M:=M) (P.eval ρ) (y.eval ρ) S∧La_d S (a.eval ρ) := by
  simp only [vp_bounded_rel_member_m,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    vp_bounded_seed_read Z.1,vp_bounded_la_sat Z,Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken]
  refine exists_congr fun S=>?_ 
  have seediff := vp_bounded_seed_iff Z (S:=S) hw kc lc kl vt envelope ps yf
  have note (seed : Seed (M:=M) (P.eval ρ) (y.eval ρ) S) :=
    ordinal_real_relative_zfc Z hw (fun b hb=>kc.1.1.mem (ps b hb)) yf seed
  have iff (seed : Seed (M:=M) (P.eval ρ) (y.eval ρ) S) :
      La_d S (a.eval ρ) ↔ ∃B,M.mem B (V.eval ρ)∧M.TransitiveSet B∧
        M.mem (a.eval ρ) B∧∃sb : M.mem S B,GhReadyAt (M:=M) S B sb := by
    obtain ⟨D,dt,sd,ad,small⟩ := vp_small_seed_and_object_support Z hw kc ps yf seed ct ac sz
    exact vp_bounded_constructible_read Z hw kc lc kl wl seed.transitive (note seed)
      dt sd ad small envelope
  constructor
  · rintro ⟨_,seed,read⟩
    have t := seediff.mp seed
    exact ⟨t,(iff t).mpr read⟩
  · rintro ⟨seed,la⟩
    have bseed := seediff.mpr seed
    exact ⟨bseed.1,bseed,(iff seed).mp la⟩

#print axioms vp_bounded_seed_iff
#print axioms vp_bounded_rel_member_sat
end UltimateL.RouteCol

