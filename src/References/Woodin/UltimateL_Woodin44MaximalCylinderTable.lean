import UltimateL_Woodin44SectionFiniteHeight

/-! The terminal-cylinder fragment of the actual named section comparison
has a *single* native domain table for all lengths and all negative
parameters. Coordinates are encoded as ((s,x),(x',y)). Only positive
inputs x,x' are admitted, and x' must attain the last live real cylinder
above s. This does not apply to negative boundary reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N D : Structure.{0}} (W : N.Models ZF) (Z : D.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate MaximalCylinder / maximalCylinder_m (w B s x x' y) in N :=
  ⟪x ∈ B ∧ x' ∈ B ∧ y ∉ B ∧
    ∃ n ∈ w, fn0_sat_l(n,w,s) ∧ (∀ p ∈ s, p ∈ x) ∧ (∀ p ∈ s, p ∈ x') ∧ (∀ p ∈ s, p ∈ y) ∧
    ∃ m ∈ w, (∀ i ∈ n, i ∈ m) ∧ SectionDigitsAgree(w,m,x',y) ∧
      ∃ l ∈ w, KP.succ0_sat_l(l,m) ∧ SectionNoNextReal(w,B,y,l)⟫

theorem maximalCylinder_delta {k} (w B s x x' y : Term k) :
    (maximalCylinder_m w B s x x' y).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (.neg (.mem ..))
    (.existsMem _ (.conj (fn0_delta_l ..) (.conj (.forallMem _ (.mem ..))
    (.conj (.forallMem _ (.mem ..)) (.conj (.forallMem _ (.mem ..))
    (.existsMem _ (.conj (.forallMem _ (.mem ..)) (.conj (sectionDigitsAgree_delta ..)
    (.existsMem _ (.conj (KP.succ0_delta_l ..) (sectionNoNextReal_delta ..)))))))))))))

set_predicate MarkedMaxCode / markedMaxCode_m (w B S R Q P t) in N :=
  ⟪∃ u ∈ Q, ∃ v ∈ P, kpair0_sat_l(t,u,v) ∧
    ∃ s ∈ S, ∃ x ∈ R, kpair0_sat_l(u,s,x) ∧
    ∃ x' ∈ R, ∃ y ∈ R, kpair0_sat_l(v,x',y) ∧ MaximalCylinder(w,B,s,x,x',y)⟫

include W Z in
theorem section_maximal_cylinder_absolute (e : FullMap N D) (w B s x x' y : N.Domain) :
    MaximalCylinder w B s x x' y ↔ MaximalCylinder (e.map w) (e.map B)
      (e.map s) (e.map x) (e.map x') (e.map y) := by
  let v : Env N 6 := ⟨fun k => [w,B,s,x,x',y].get k,fun _ => w⟩
  exact (maximalCylinder_sat_l W.1 v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e.map e.inj e.full (maximalCylinder_delta ..) v).trans
      (maximalCylinder_sat_l Z.1 (image_env_l e.map v) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

include W in
/-- The graph of the partial true slice is returned as an actual N set,
rather than as a family chosen independently for each external y. -/
theorem section_all_maximal_cylinders_table {w R B : N.Domain} (real : Baire_d I w R) :
    ∃ S Q P A G : N.Domain, Fseq_space_d I w w S ∧ N.IsCartesianProduct I Q S R ∧
        N.IsCartesianProduct I P R R ∧ N.IsCartesianProduct I A Q P ∧ N.MemberSubset G A ∧
      ∀ s x x' y u v t, N.mem s S → N.mem x R → N.mem x' R → N.mem y R →
        KPair_d N u s x → KPair_d N v x' y → KPair_d N t u v →
        (N.mem t G ↔ MaximalCylinder w B s x x' y) := by
  obtain ⟨S,sp⟩ := ZF.fseq_space_exists_l I W real.1 w
  obtain ⟨Q,cq⟩ := ZF.exists_cartesianProduct W I S R
  obtain ⟨P,cp⟩ := ZF.exists_cartesianProduct W I R R
  obtain ⟨A,ca⟩ := ZF.exists_cartesianProduct W I Q P
  obtainₛ G,read := ⟪t ∈ A | MarkedMaxCode(w,B,S,R,Q,P,t)⟫
  refine ⟨S,Q,P,A,G,sp,cq,cp,ca,fun t tg => ((read t).mp tg).1,?_⟩
  intro s x x' y u v t ss xr x'r yr us vx tp
  have uq := (cq u).mpr ⟨s,ss,x,xr,us⟩
  have vp := (cp v).mpr ⟨x',x'r,y,yr,vx⟩
  constructor
  · intro tg
    obtain ⟨_,i,_,j,_,ij,p,_,q,_,pq,r,_,a,_,ra,test⟩ := (read t).mp tg
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N ij tp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N pq us
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N ra vx
    exact test
  · intro test
    exact (read t).mpr ⟨(ca t).mpr ⟨u,uq,v,vp,tp⟩,u,uq,v,vp,tp,s,ss,x,xr,us,x',x'r,y,yr,vx,test⟩

include W in
/-- Every negative real outside the closure of E, with any actually
valid name at n, has a maximizing positive name at a last live m≥n.
The length can be nonstandard in the ambient metatheory. -/
theorem section_last_live_prefix {w R B x y n : N.Domain} (real : Baire_d I w R)
    (nw : N.mem n w) (xb : N.mem x B) (xn : SectionDigitsAgree w n x y)
    (exit : ∃ j, N.mem j w ∧ SectionNoNextReal w B y j) :
    ∃ m l v, N.mem m w ∧ N.mem l w ∧ N.SuccessorOf l m ∧
      N.MemberSubset n m ∧ N.mem v B ∧ SectionDigitsAgree w m v y ∧ SectionNoNextReal w B y l := by
  obtainₛ D₀,cut := ⟪j ∈ w | SectionNoNextReal(w,B,y,j)⟫
  obtain ⟨j,jw,dead⟩ := exit
  obtain ⟨l,ld,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP W) ⟨j,(cut j).mpr ⟨jw,dead⟩⟩
  obtain ⟨lw,dl⟩ := (cut l).mp ld
  rcases Internal.omega_cases_l (ZF.modelsKP W) real.1 lw with empty | ⟨m,mw,lm⟩
  · exact (dl x xb (fun i il => (empty i il).elim)).elim
  have live : ¬ SectionNoNextReal w B y m := fun d => least m ((cut m).mpr ⟨mw,d⟩) lm.predecessor_mem
  have ex : ∃ v, N.mem v B ∧ SectionDigitsAgree w m v y := Classical.byContradiction fun no =>
    live (fun v vb h => no ⟨v,vb,h⟩)
  obtain ⟨v,vb,vy⟩ := ex
  have wo := real.1.isOrdinal (ZF.modelsKP W)
  have bound : N.MemberSubset n m := by
    rcases wo.compare_eq_l W.1 nw mw with eq | nm | mn
    · exact fun i hi => eq ▸ hi
    · exact (wo.mem mw).transitive.memberSubset nm
    · exfalso
      apply dl x xb
      intro i il
      rcases (lm i).mp il with im | eq
      · exact xn i ((wo.mem nw).transitive m mn i im)
      · exact xn i ((W.1.eq_of_same_members i m eq).symm ▸ mn)
  exact ⟨m,l,v,mw,lw,lm,bound,vb,vy,dl⟩

/-- Semantic endpoint on the actual core, no supplied height bound. For
any length n node a and a canonical name a' which reaches the last
live cylinder m, the actual rank(a') is exactly m−n and rank(a)≤rank(a').
The case n=m includes the empty-successor leaf rank 0. -/
theorem section_maximal_actual_heights {w Q H T R B K₀ y m l n a a' x' b' α β G : D.Domain}
    (real : Baire_d J w R) (yr : D.mem y R) (xp : D.mem x' B) (xr : D.mem x' R)
    (core : GhActualLeftCore Z w Q H T R B K₀) (space : Fseq_space_d J w Q H)
    (height : SectionHeight Z w Q K₀ y G)
    (nw : D.mem n w) (mw : D.mem m w) (nm : n=m ∨ D.mem n m)
    (succ : D.SuccessorOf l m) (dead : SectionNoNextReal w B y l)
    (xfollows : SectionDigitsAgree w m x' y) (left : GhChartLeftmost Z w Q H T x' b')
    (an : Fn0_d n Q a) (a'n : Fn0_d n Q a') (suba' : D.MemberSubset a' b')
    (ax : Rd_entry_d a α G) (bx : Rd_entry_d a' β G) :
    D.mem β w ∧ D.IsOrdinalAddition J m n β ∧ (α=β ∨ D.mem α β) := by
  obtain ⟨C,S,sec,edge,wr⟩ := height
  have wo := real.1.isOrdinal (ZF.modelsKP Z)
  let yf := fn0_of_function_l (ZF.modelsKP Z) ((real.2 y).mp yr)
  obtain ⟨d,dw,add⟩ := section_finite_remainder Z real.1 nw mw nm
  have cut (t) (tc : D.mem t C) : ∃ k, D.mem k w ∧ Fn0_d k Q t ∧ (k=m ∨ D.mem k m) := by
    have tk := sec.1 _ tc
    obtain ⟨k,kw,tf,tmatch⟩ := (sec.2 _ tk).mp tc
    obtain ⟨_,x,b,xr',xb,lb,tb⟩ := (core t).mp tk
    have ag := (section_match_named_prefix Z real.1 kw (fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp xr'))
      yf lb.1.1 lb.1.2.2 tf tb).mp tmatch
    refine ⟨k,kw,tf,?_⟩
    rcases wo.compare_eq_l Z.1 kw mw with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    · exfalso
      apply dead x xb
      intro i il
      apply ag i
      rcases (succ i).mp il with im|eq
      · exact (wo.mem kw).transitive m gt i im
      · exact (Z.1.eq_of_same_members i m eq).symm ▸ gt
  have through (t k) (kw : D.mem k w) (km : k=m ∨ D.mem k m) (tf : Fn0_d k Q t)
      (tb : D.MemberSubset t b') : D.mem t C := by
    have tk := (core t).mpr ⟨(space t).mpr ⟨k,kw,fn0_function_l (ZF.modelsKP Z) tf⟩,x',b',xr,xp,left,tb⟩
    have ag : SectionDigitsAgree w k x' y := fun i ik => xfollows i (km.elim (fun h => h ▸ ik)
      (fun lt => (wo.mem mw).transitive k lt i ik))
    exact (sec.2 _ tk).mpr ⟨k,kw,tf,(section_match_named_prefix Z real.1 kw
      (fn0_of_function_l (ZF.modelsKP Z) ((real.2 x').mp xr)) yf left.1.1 left.1.2.2 tf tb).mpr ag⟩
  have upper := finite_section_rank_upper Z real.1 edge wr mw cut nw an dw add ax
  have upβ := finite_section_rank_upper Z real.1 edge wr mw cut nw a'n dw add bx
  have lowβ := finite_section_rank_lower Z real.1 edge wr mw left.1.1 through nw nm a'n suba' dw add bx
  have eq : β=d := upβ.elim id (fun lt => lowβ.elim Eq.symm (fun gt =>
    (KP.mem_irrefl_d (ZF.modelsKP Z) β ((wr.2.2 a' β bx).1.transitive d gt β lt)).elim))
  exact eq.symm ▸ ⟨dw,add,upper⟩

#print axioms section_maximal_actual_heights
#print axioms section_last_live_prefix
#print axioms section_maximal_cylinder_absolute
#print axioms section_all_maximal_cylinders_table
end UltimateL.Intro.RankMarker