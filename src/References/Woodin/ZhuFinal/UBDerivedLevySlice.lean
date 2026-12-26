import UBDerivedProductReverse
import UltimateL_LevyCollapse
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- Finite Levy partial functions on just the indicated coordinates,
with the full original values below each coordinate. -/
structure ZhuLevySlice (w lam K D P R : M.Domain) : Prop where
  positions : M.IsCartesianProduct I K lam w
  conditions : ∀ p,M.mem p P↔Fn_d I w K lam p∧LevyValues w D p
  order : ∀ p q,Entry_d M p q R↔M.mem p P∧M.mem q P∧M.MemberSubset q p

include Z in
theorem zhu_levy_slice_exists {w lam K D : M.Domain}
    (pos : M.IsCartesianProduct I K lam w) :
    ∃ P R,ZhuLevySlice Z w lam K D P R := by
  obtain ⟨B,hB⟩ := ZF.fn_set_l I Z w K lam
  obtainₛ P,hP := ⟪p ∈ B | LevyValues(w,D,p)⟫
  let φ : BinarySchema 0 := {code:=closedₛ Formula.subset .newest (.bound 1)}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _=>P⟩
  obtain ⟨R,_,hR0⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ P
  have hR p q : Entry_d M p q R↔M.mem p P∧M.mem q P∧M.MemberSubset q p := by
    have h := hR0 p q
    simp only [φ,schema_eval,Formula.satisfies_subset_iff] at h
    exact h
  exact ⟨P,R,⟨pos,fun p=>(hP p).trans (and_congr (hB p) Iff.rfl),hR⟩⟩

include Z in
theorem ZhuLevySlice.poset {w lam K D P R : M.Domain} (s : ZhuLevySlice Z w lam K D P R) :
    Cond_order_d M P R P :=
  ⟨fun p hp=>(s.order p p).mpr ⟨hp,hp,fun _ h=>h⟩,
   fun p q r hp _hq hr pq qr=>(s.order p r).mpr ⟨hp,hr,fun x hx=>((s.order p q).mp pq).2.2 x (((s.order q r).mp qr).2.2 x hx)⟩,
   fun p _ h=>(KP.mem_irrefl_d (ZF.modelsKP Z) P ((s.order p P).mp h).2.1).elim⟩

include Z in
theorem ZhuLevySlice.empty {w lam K D P R o : M.Domain} (s : ZhuLevySlice Z w lam K D P R)
    (hw : M.IsOmega w) (empty : ∀x,¬M.mem x o) :
    M.mem o P∧∀p,M.mem p P→Entry_d M p o R := by
  have h : M.mem o P := (s.conditions o).mpr ⟨ZF.fn_empty_l I Z hw empty,fun _ _ ⟨a,_,ao⟩=>(empty _ ao).elim⟩
  exact ⟨h,fun p hp=>(s.order p o).mpr ⟨hp,h,fun x hx=>(empty _ hx).elim⟩⟩

include Z in
/-- Bound all entries of a slice condition by its visible
coordinate subset; no new finite conditions are invented. -/
theorem zhu_levy_slice_cut {w lam K D P R d K0 p : M.Domain}
    (s : ZhuLevySlice Z w lam K D P R) (hp : M.mem p P)
    (pos0 : M.IsCartesianProduct I K0 d w) :
    ∃ q,M.IsRestrictionOf I q p K0∧Fn_d I w K lam q∧LevyValues w d q := by
  letₛ q := ⟪p ↾ K0⟫ using I
  have sub : M.MemberSubset q p := fun a aq=>by
    obtain ⟨x,y,pair⟩ := hq.1 a aq
    obtain ⟨b,bb,bp⟩ := ((hq.2 x y).mp ⟨a,pair,aq⟩).2
    exact (kpair_unique_l M Z.1 bb pair) ▸ bp
  have pp := (s.conditions p).mp hp
  refine ⟨q,hq,⟨pfn_subset_l I pp.1.1 sub,ZF.finite_subset_l I Z pp.1.2 sub⟩,?_⟩
  intro x y xy
  obtain ⟨ξ,ξd,n,nw,px⟩ := (pos0 x).mp ((hq.2 x y).mp xy).1
  obtain ⟨δ,δD,k,kw,py,yδ⟩ := pp.2 x y ((hq.2 x y).mp xy).2
  obtain ⟨eq,_⟩ := kpair_injective_l M py px
  exact ⟨ξ,ξd,n,nw,px,eq ▸ yδ⟩

include Z in
/-- Exact partition of the Levy partial functions by two disjoint
coordinate sets. The graph is a genuine dense order map, surjective
onto the old conditions. -/
theorem zhu_levy_slice_product {w lam K D D0 D1 P R Q T A U : M.Domain}
    (hw : M.IsOmega w)
    (whole : ZhuLevySlice Z w lam K D P R)
    (left : ZhuLevySlice Z w lam K D0 Q T)
    (right : ZhuLevySlice Z w lam K D1 A U)
    (part : ∀ξ,M.mem ξ D↔M.mem ξ D0∨M.mem ξ D1)
    (disj : ∀ξ,M.mem ξ D0→¬M.mem ξ D1) :
    ∃ C S F,Prod_d Z Q T A U C S∧Cond_order_d M C S C∧
      Dmap_d C S C P R P F∧
      (∀ c p,Entry_d M c p F↔M.mem c C∧∃ q a,KPair_d M c q a∧
        ∀x,M.mem x p↔M.mem x q∨M.mem x a) := by
  obtain ⟨C,S,prod,OC⟩ := product_order_l Z (left.poset Z) (right.poset Z)
  have join q a (hq:M.mem q Q) (ha:M.mem a A) :
      ∃ p,M.mem p P∧∀x,M.mem x p↔M.mem x q∨M.mem x a := by
    obtain ⟨qp,qv⟩ := (left.conditions q).mp hq
    obtain ⟨ap,av⟩ := (right.conditions a).mp ha
    obtain ⟨p,pr⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) q a
    have entries x y : Entry_d M x y p↔Entry_d M x y q∨Entry_d M x y a := by
      constructor
      · rintro ⟨b,bxy,bp⟩
        exact ((pr b).mp bp).elim (fun h=>Or.inl ⟨b,bxy,h⟩) (fun h=>Or.inr ⟨b,bxy,h⟩)
      · rintro (⟨b,bxy,bq⟩|⟨b,bxy,ba⟩)
        · exact ⟨b,bxy,(pr b).mpr (.inl bq)⟩
        · exact ⟨b,bxy,(pr b).mpr (.inr ba)⟩
    have no {x y z} (h1:Entry_d M x y q) (h2:Entry_d M x z a) : False := by
      obtain ⟨ξ,ξd,n,nw,px,_⟩ := qv x y h1
      obtain ⟨δ,δd,k,kw,py,_⟩ := av x z h2
      exact disj ξ ξd ((kpair_injective_l M py px).1 ▸ δd)
    refine ⟨p,(whole.conditions p).mpr ⟨⟨⟨⟨?_,?_⟩,?_⟩,
      ZF.finite_union_l I Z hw qp.2 ap.2 pr⟩,?_⟩,pr⟩
    · intro v vp
      exact ((pr v).mp vp).elim (qp.1.1.1 v) (ap.1.1.1 v)
    · intro x y z hy hz
      rcases (entries x y).mp hy with h|h <;> rcases (entries x z).mp hz with k|k
      · exact qp.1.1.2 x y z h k
      · exact (no h k).elim
      · exact (no k h).elim
      · exact ap.1.1.2 x y z h k
    · intro x y h
      exact ((entries x y).mp h).elim (qp.1.2 x y) (ap.1.2 x y)
    · intro x y h
      rcases (entries x y).mp h with h|h
      · obtain ⟨ξ,ξd,n,nw,px,yξ⟩ := qv x y h
        exact ⟨ξ,(part ξ).mpr (.inl ξd),n,nw,px,yξ⟩
      · obtain ⟨ξ,ξd,n,nw,px,yξ⟩ := av x y h
        exact ⟨ξ,(part ξ).mpr (.inr ξd),n,nw,px,yξ⟩
  letₛ (point) F := ⟪c ∈ C ↦ p ∈ P | ∃ q a,KPair_d(c,q,a)∧(∀x,x∈p↔x∈q∨x∈a)⟫ using I with fn,read
  case value =>
    intro c hc
    obtain ⟨q,hq,a,ha,cp⟩ := (prod.pair c).mp hc
    obtain ⟨p,hp,pr⟩ := join q a hq ha
    refine ⟨p,hp,⟨q,a,cp,pr⟩,?_⟩
    intro p' ⟨q',a',cp',pr'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cp'
    exact Z.1.eq_of_same_members p p' fun x=>(pr x).trans (pr' x).symm
  have ordered c d p r (cp : Entry_d M c p F) (dr : Entry_d M d r F) :
      Entry_d M p r R↔Entry_d M c d S := by
    obtain ⟨hc,q,a,cqa,pr⟩ := (read c p).mp cp
    obtain ⟨hd,u,v,duv,rr⟩ := (read d r).mp dr
    obtain ⟨hq,ha⟩ := prod.components_l Z hc cqa
    obtain ⟨hu,hv⟩ := prod.components_l Z hd duv
    have pq := (left.conditions q).mp hq
    have pa := (right.conditions a).mp ha
    have pu := (left.conditions u).mp hu
    have pv := (right.conditions v).mp hv
    refine ((whole.order p r).trans (and_iff_right (fn.output_mem_of_pairMember cp))).trans
      ((and_iff_right (fn.output_mem_of_pairMember dr)).trans ?_)
    refine Iff.trans ?_ ((prod.pair_order_l Z hc hd cqa duv).trans (and_congr
      ((left.order q u).trans (and_iff_right hq |>.trans (and_iff_right hu)))
      ((right.order a v).trans (and_iff_right ha |>.trans (and_iff_right hv))))).symm
    constructor
    · intro sub
      refine ⟨?_,?_⟩
      · intro x xu
        rcases (pr x).mp (sub x ((rr x).mpr (.inl xu))) with h|h
        · exact h
        · obtain ⟨i,y,kp⟩ := pu.1.1.1.1 x xu
          obtain ⟨ξ,ξd,n,nw,pp,_⟩ := pu.2 i y ⟨x,kp,xu⟩
          obtain ⟨δ,δd,m,mw,qq,_⟩ := pa.2 i y ⟨x,kp,h⟩
          exact (disj ξ ξd ((kpair_injective_l M qq pp).1 ▸ δd)).elim
      · intro x xv
        rcases (pr x).mp (sub x ((rr x).mpr (.inr xv))) with h|h
        · obtain ⟨i,y,kp⟩ := pv.1.1.1.1 x xv
          obtain ⟨ξ,ξd,n,nw,pp,_⟩ := pv.2 i y ⟨x,kp,xv⟩
          obtain ⟨δ,δd,m,mw,qq,_⟩ := pq.2 i y ⟨x,kp,h⟩
          exact (disj δ δd ((kpair_injective_l M pp qq).1 ▸ ξd)).elim
        · exact h
    · rintro ⟨qu,av⟩ x xr
      exact (pr x).mpr (((rr x).mp xr).elim (fun h=>Or.inl (qu x h)) (fun h=>Or.inr (av x h)))
  have onto p (hp : M.mem p P) : ∃ c,Entry_d M c p F := by
    obtain ⟨K0,pos0⟩ := ZF.exists_cartesianProduct Z I D0 w
    obtain ⟨K1,pos1⟩ := ZF.exists_cartesianProduct Z I D1 w
    obtain ⟨q,qr,qfn,qv⟩ := zhu_levy_slice_cut Z whole hp pos0
    obtain ⟨a,ar,afn,av⟩ := zhu_levy_slice_cut Z whole hp pos1
    have hq := (left.conditions q).mpr ⟨qfn,qv⟩
    have ha := (right.conditions a).mpr ⟨afn,av⟩
    obtain ⟨c,cp⟩ := I.total q a
    refine ⟨c,(read c p).mpr ⟨(prod.pair c).mpr ⟨q,hq,a,ha,cp⟩,q,a,cp,?_⟩⟩
    intro x
    constructor
    · intro xp
      obtain ⟨i,y,kp⟩ := ((whole.conditions p).mp hp).1.1.1.1 x xp
      obtain ⟨ξ,ξd,n,nw,pp,_⟩ := ((whole.conditions p).mp hp).2 i y ⟨x,kp,xp⟩
      rcases (part ξ).mp ξd with h|h
      · obtain ⟨v,vp,vq⟩ := (qr.2 i y).mpr ⟨(pos0 i).mpr ⟨ξ,h,n,nw,pp⟩,⟨x,kp,xp⟩⟩
        exact Or.inl ((kpair_unique_l M Z.1 vp kp) ▸ vq)
      · obtain ⟨v,vp,va⟩ := (ar.2 i y).mpr ⟨(pos1 i).mpr ⟨ξ,h,n,nw,pp⟩,⟨x,kp,xp⟩⟩
        exact Or.inr ((kpair_unique_l M Z.1 vp kp) ▸ va)
    · rintro (h|h)
      · obtain ⟨i,y,kp⟩ := qr.1 x h
        obtain ⟨v,vp,vp'⟩ := ((qr.2 i y).mp ⟨x,kp,h⟩).2
        exact (kpair_unique_l M Z.1 vp kp) ▸ vp'
      · obtain ⟨i,y,kp⟩ := ar.1 x h
        obtain ⟨v,vp,vp'⟩ := ((ar.2 i y).mp ⟨x,kp,h⟩).2
        exact (kpair_unique_l M Z.1 vp kp) ▸ vp'
  have nz {x B : M.Domain} (hx : M.mem x B) : x≠B := fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ hx)
  exact ⟨C,S,F,prod,OC,dmap_of_order_l (whole.poset Z)
    (fun v hv _=>(fn.2.2 v hv).imp fun _ h=>h.2)
    (fun _ _ vp=>⟨⟨fn.input_mem_of_pairMember vp,nz (fn.input_mem_of_pairMember vp)⟩,
      fn.output_mem_of_pairMember vp,nz (fn.output_mem_of_pairMember vp)⟩)
    fn.1.2 ordered (fun p hp _=>by obtain ⟨c,cp⟩:=onto p hp;exact ⟨c,p,cp,(whole.poset Z).refl p hp⟩),read⟩

#print axioms zhu_levy_slice_exists
#print axioms zhu_levy_slice_cut
#print axioms zhu_levy_slice_product
end UltimateL.RouteCol
