import UltimateL_WoodinGHLarsonAlmostDisjointReadout
import YesMetaZFC.SetTheory.Card.Finite

/-! The almost-disjoint generic filter is recoverable from the single
real which is the union of its finite stems. The ground argument uses
actual finite unions and a genuine dense compatibility test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_ad_filter_recover {w κ B Y T P R p s F : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    {G : M.Domain → Prop} (g : Generic_d M P R P G)
    (A : M.Domain → Prop)
    (read : ∀ m, A m ↔ ∃ q t H, G q ∧ KPair_d M q t H ∧ M.mem m t)
    (pp : M.mem p P) (pt : KPair_d M p s F) :
    G p ↔ (∀ m, M.mem m s → A m) ∧
      (∀ m, A m → ¬ M.mem m s → Co_code_avoid_d Y T F m) := by
  have forward {q t H} (qg : G q) (qt : KPair_d M q t H) :
      (∀ m, M.mem m t → A m) ∧ (∀ m, A m → ¬ M.mem m t → Co_code_avoid_d Y T H m) := by
    refine ⟨fun m mt => (read m).mpr ⟨q,t,H,qg,qt,mt⟩,?_⟩
    intro m ma nt
    obtain ⟨q',s',F',q'g,qt',ms⟩ := (read m).mp ma
    obtain ⟨r,rg,rq,rq'⟩ := g.directed q q' qg q'g
    have rp := (g.proper r rg).1
    obtain ⟨u,V,rt,_⟩ := (O.point r).mp rp
    have mu := ((O.edge rp (g.proper q' q'g).1 rt qt').mp rq').1 m ms
    exact ((O.edge rp (g.proper q qg).1 rt qt).mp rq).2.2 m mu nt
  refine ⟨fun pg => forward pg pt,?_⟩
  intro ok
  have compatible q (qg : G q) : Cmp_d M P R P q p := by
    have qp := (g.proper q qg).1
    obtain ⟨t,H,qt,d⟩ := (O.point q).mp qp
    obtain ⟨s',F',pt',c⟩ := (O.point p).mp pp
    obtain ⟨rfl,rfl⟩ := J.injective pt pt'
    have qok := forward qg qt
    obtainₛ u,uu := ⟪s ∪ t⟫
    obtainₛ V,vv := ⟪F ∪ H⟫
    obtain ⟨r,rt⟩ := J.total u V
    have rp := (O.point r).mpr ⟨u,V,rt,
      fun m mu => ((uu m).mp mu).elim (c.1 m) (d.1 m),
      ZF.finite_union_l J Z hw c.2.1 d.2.1 uu,
      fun i iV => ((vv i).mp iV).elim (c.2.2.1 i) (d.2.2.1 i),
      ZF.finite_union_l J Z hw c.2.2.2 d.2.2.2 vv⟩
    have rq := (O.edge rp qp rt qt).mpr ⟨fun m mt => (uu m).mpr (.inr mt),
      fun j jH => (vv j).mpr (.inr jH),fun m mu nt =>
        qok.2 m (ok.1 m (((uu m).mp mu).resolve_right nt)) nt⟩
    have rp' := (O.edge rp pp rt pt).mpr ⟨fun m ms => (uu m).mpr (.inl ms),
      fun j jF => (vv j).mpr (.inl jF),fun m mu ns =>
        ok.2 m (qok.1 m (((uu m).mp mu).resolve_left ns)) ns⟩
    exact ⟨r,⟨rp,fun eq => KP.mem_irrefl_d K P (eq ▸ rp),rq⟩,rp'⟩
  obtainₛ D,dd := ⟪q ∈ P | rd_entry0_sat_l(q,p,R) ∨ ¬ Cmp_d(P,R,P,q,p)⟫
  obtain ⟨b,bg⟩ := g.inhabited
  have dense : Dense_d M P R P (fun r => M.mem r D) b := by
    intro q qb
    by_cases cmp : Cmp_d M P R P q p
    · obtain ⟨r,rq,rp⟩ := cmp
      exact ⟨r,rq,(dd r).mpr ⟨rq.1,.inl rp⟩⟩
    · exact ⟨q,below_refl_l O.order qb.1 qb.2.1,(dd q).mpr ⟨qb.1,.inr cmp⟩⟩
  obtain ⟨q,qg,qD⟩ := g.meets b bg D dense
  exact g.upward q p qg pp ((((dd q).mp qD).2).resolve_right (fun nc => nc (compatible q qg)))

#print axioms gh_larson_ad_filter_recover
/-- This definition of the reconstructed filter is bounded in the
real and the old row data. Finite-condition components are looked up
in the *old* bounding set V. -/
set_predicate GhLarsonADRecovered / ghLarsonADRecovered_m (V Y T a p) in M :=
  ⟪∃ s ∈ V, ∃ F ∈ V, kpair0_sat_l(p,s,F) ∧ s ⊆ a ∧
    ∀ m ∈ a, m ∉ s → Co_code_avoid_d(Y,T,F,m)⟫

theorem gh_larson_ad_recovered_delta {n} (V Y T a p : Term n) :
    (ghLarsonADRecovered_m V Y T a p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (.atom ..)
    (.forallMem _ (.imp (.neg (.mem ..))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (.mem ..))))))))))

include Z in
/-- The actual real, read as the union of stems, recovers precisely
the image of the original generic on the old conditions in N. -/
theorem gh_larson_ad_image_real_recovers
    {N : Structure.{v}} (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {w κ B V Y T P R : M.Domain} (O : Co_code_poset_d K w κ B Y T P R)
    (hw : M.IsOmega w) (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf V κ)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) {H a : N.Domain}
    (members : ∀ p, N.mem p H ↔ ∃ q, G q ∧ e q = p)
    (read : ∀ n, N.mem n a ↔ N.mem n (e w) ∧ Co_code_real_member0_d (e V) H n) :
    ∀ p, M.mem p P → (G p ↔ GhLarsonADRecovered (M:=N) (e V) (e Y) (e T) a (e p)) := by
  let L := kp_pair_l (ZF.modelsKP W)
  have me {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have re a b C : Rd_entry_d a b C ↔ Rd_entry_d (e a) (e b) (e C) :=
    image_entry_iff_l e ei ef (KP.exists_pair K) W.1 a b C
  have bound {p s F} (pp : M.mem p P) (pt : KPair_d M p s F) :
      M.mem s V ∧ M.mem F V ∧ M.MemberSubset s w := by
    obtain ⟨t,H,pt',c⟩ := (O.point p).mp pp
    obtain ⟨rfl,rfl⟩ := J.injective pt pt'
    exact ⟨(pow s).mpr (fun n ns => wk n (c.1 n ns)),
      (pow F).mpr (fun i iF => (c.2.2.1 i iF).1),c.1⟩
  have bits m : N.mem (e m) a ↔ ∃ p s F, G p ∧ KPair_d M p s F ∧ M.mem m s := by
    constructor
    · intro h
      obtain ⟨_,p,pg,s,sV,F,FV,tag,ms⟩ := (read (e m)).mp h
      obtain ⟨q,qg,rfl⟩ := (members p).mp pg
      obtain ⟨s₀,_,rfl⟩ := (ef V s).mp sV
      obtain ⟨F₀,_,rfl⟩ := (ef V F).mp FV
      obtain ⟨p,pt⟩ := J.total s₀ F₀
      have eq := ei (L.unique (image_kpair_l e ef pt) tag)
      exact ⟨q,s₀,F₀,qg,eq ▸ pt,me.mp ms⟩
    · rintro ⟨p,s,F,pg,pt,ms⟩
      obtain ⟨sV,FV,sw⟩ := bound (g.proper p pg).1 pt
      exact (read (e m)).mpr ⟨me.mpr (sw m ms),e p,(members (e p)).mpr ⟨p,pg,rfl⟩,
        e s,me.mpr sV,e F,me.mpr FV,image_kpair_l e ef pt,me.mpr ms⟩
  have avoid {m F} : Co_code_avoid_d Y T F m ↔ Co_code_avoid_d (e Y) (e T) (e F) (e m) := by
    constructor
    · intro h i iF t tY it mt
      obtain ⟨i₀,iF₀,rfl⟩ := (ef F i).mp iF
      obtain ⟨t₀,tY₀,rfl⟩ := (ef Y t).mp tY
      exact h i₀ iF₀ t₀ tY₀ ((re i₀ t₀ T).mpr it) (me.mp mt)
    · intro h i iF t tY it mt
      exact h (e i) (me.mpr iF) (e t) (me.mpr tY) ((re i t T).mp it) (me.mpr mt)
  intro p pp
  obtain ⟨s,F,pt,_⟩ := (O.point p).mp pp
  refine (gh_larson_ad_filter_recover Z O hw g (fun m => N.mem (e m) a) bits pp pt).trans ⟨?_,?_⟩
  · intro hs
    obtain ⟨sV,FV,_⟩ := bound pp pt
    refine ⟨e s,me.mpr sV,e F,me.mpr FV,image_kpair_l e ef pt,?_,?_⟩
    · intro n ns
      obtain ⟨m,ms,rfl⟩ := (ef s n).mp ns
      exact hs.1 m ms
    · intro n na ns
      obtain ⟨m,_,rfl⟩ := (ef w n).mp ((read n).mp na).1
      exact avoid.mp (hs.2 m na (fun ms => ns (me.mpr ms)))
  · rintro ⟨s',_,F',_,pt',ss,old⟩
    obtain ⟨rfl,rfl⟩ := L.injective pt' (image_kpair_l e ef pt)
    exact ⟨fun m ms => ss (e m) (me.mpr ms),fun m ma ns =>
      avoid.mpr (old (e m) ma (fun ms => ns (me.mp ms)))⟩

include Z in
/-- Separation in an intermediate model which contains the old poset,
its old parameter sets and the actual coding real. Every element of the
image is tested using the same bounded formula in the larger model. -/
theorem gh_larson_ad_recovered_set
    {N : Structure.{v}} (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (V Y T a P : M.Domain) :
    ∃ H, ∀ p, N.mem p (e H) ↔ N.mem p (e P) ∧
      GhLarsonADRecovered (M:=N) (e V) (e Y) (e T) (e a) p := by
  obtainₛ H,hh := ⟪p ∈ P | GhLarsonADRecovered(V,Y,T,a,p)⟫
  have form p : GhLarsonADRecovered (M:=M) V Y T a p ↔
      GhLarsonADRecovered (M:=N) (e V) (e Y) (e T) (e a) (e p) := by
    let ρ : Env M 5 := ⟨fun i => [V,Y,T,a,p].get i,fun _ => V⟩
    exact (ghLarsonADRecovered_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e ei ef (gh_larson_ad_recovered_delta ..) ρ).trans
        (ghLarsonADRecovered_sat_l W.1 (image_env_l e ρ)
          (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  refine ⟨H,fun p => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨q,qH,rfl⟩ := (ef H p).mp h
    obtain ⟨qp,re⟩ := (hh q).mp qH
    exact ⟨(ef P (e q)).mpr ⟨q,qp,rfl⟩,(form q).mp re⟩
  · rintro ⟨hp,re⟩
    obtain ⟨q,qp,rfl⟩ := (ef P p).mp hp
    exact (ef H (e q)).mpr ⟨q,(hh q).mpr ⟨qp,(form q).mpr re⟩,rfl⟩

#print axioms gh_larson_ad_image_real_recovers
#print axioms gh_larson_ad_recovered_set

end UltimateL.Intro.RankMarker
