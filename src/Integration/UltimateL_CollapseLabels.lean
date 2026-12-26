import UltimateL_OpenCollapse

/-! # Open labels of bounded collapse conditions -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

structure Labels (B E P U b L : M.Domain) : Prop where
  bounds : ∀ p V, Entry_d M p V L → M.mem p P ∧ M.mem V B ∧ M.MemberSubset b p
  dense : ∀ p, M.mem p P → M.MemberSubset b p →
    ∃ q V, Entry_d M q V L ∧ M.MemberSubset p q
  move : ∀ p V, Entry_d M p V L → ∀ W, M.mem W B → M.MemberSubset W V →
    ∃ q A, Entry_d M q A L ∧ M.MemberSubset p q ∧ M.MemberSubset A W
  meet : ∀ p V, Entry_d M p V L → ∀ q, M.mem q P → M.MemberSubset p q →
    ∃ r A, Entry_d M r A L ∧ M.MemberSubset q r ∧ M.MemberSubset A V
  compatible : ∀ p V q W, Entry_d M p V L → Entry_d M q W L →
    Cmp_d M P U P p q → ∃ x, M.mem x V ∧ M.mem x W
  start : ∀ W, M.mem W B → ∃ p V, Entry_d M p V L ∧ M.MemberSubset V W
  order : Cond_order_d M B E B

variable {X T B E F R D S a σ α ω K P U b π : M.Domain}
    (opens : OpenPoset (M := M) X T B E) (prod : Prod_d Z B E F R D S)
    (ds : Cond_order_d M D S D) (fr : Cond_order_d M F R F)
    (ha : M.mem a D) (map : Dmap_at_d F R F D S D σ a)
    (top : ∀ y, M.mem y D → Entry_d M y a S)
    (levy : Levy Z ω α K P U) (hb : M.mem b P) (lev : Dmap_at_d F R F P U P π b)

include opens prod ds fr ha map top levy hb lev in
theorem labels_exist :
    ∃ L, Labels (M := M) B E P U b L := by
  have zf := Z
  obtain ⟨Y,car⟩ := ZF.exists_cartesianProduct Z I P B
  obtainₛ L,h := ⟪z ∈ Y | ∃ p V t y s, kpair0_sat_l(z,p,V) ∧
    entry_sat_l(t,p,π) ∧ entry_sat_l(t,y,σ) ∧ kpair0_sat_l(y,V,s)⟫
  have read (p V) : Entry_d M p V L ↔
      ∃ t y s, Entry_d M t p π ∧ Entry_d M t y σ ∧ KPair_d M y V s := by
    constructor
    · rintro ⟨z,pr,hz⟩
      obtain ⟨_,q,W,t,y,s,pr',u,v,k⟩ := (h z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
      exact ⟨t,y,s,u,v,k⟩
    · rintro ⟨t,y,s,u,v,k⟩
      obtain ⟨z,pr⟩ := I.total p V
      have hp := (lev.domain _ _ u).2.2.1
      have hv := (prod.components_l Z (map.domain _ _ v).2.2.1 k).1
      exact ⟨z,pr,(h z).mpr ⟨(car z).mpr ⟨p,hp,V,hv,pr⟩,p,V,t,y,s,pr,u,v,k⟩⟩
  have project {t y V s r} (ty : Entry_d M t y σ) (ys : KPair_d M y V s)
      (rf : M.mem r F) (rt : Entry_d M r t R) :
      ∃ z A f, Entry_d M r z σ ∧ KPair_d M z A f ∧ M.MemberSubset A V := by
    obtain ⟨z,rz⟩ := map.total r rf (not_self rf Z)
    have zd := (map.domain _ _ rz).2.2.1
    obtain ⟨A,_,f,_,zf'⟩ := (prod.pair z).mp zd
    have le := (prod.pair_order_l Z zd (map.domain _ _ ty).2.2.1 zf' ys).mp (map.mono _ _ _ _ rz ty rt)
    exact ⟨z,A,f,rz,zf',((opens.order _ _).mp le.1).2.2⟩
  have lift {t y W s} (ty : Entry_d M t y σ) (ys : KPair_d M y W s)
      {V} (hv : M.mem V B) (vw : M.MemberSubset V W) :
      ∃ r q A, Entry_d M r q π ∧ Entry_d M q A L ∧ Entry_d M r t R ∧ M.MemberSubset A V := by
    have yd := (map.domain _ _ ty).2.2.1
    obtain ⟨hw,hs⟩ := prod.components_l Z yd ys
    obtain ⟨z,zv⟩ := I.total V s
    have zd := (prod.pair z).mpr ⟨V,hv,s,hs,zv⟩
    have zy := (prod.pair_order_l Z zd yd zv ys).mpr
      ⟨(opens.order _ _).mpr ⟨hv,hw,vw⟩,fr.refl s hs⟩
    obtain ⟨r,u,rt,ru,uz⟩ := map.lower_l ds ha ty ⟨zd,not_self zd Z,zy⟩
    obtain ⟨q,rq⟩ := lev.total r rt.1 rt.2.1
    obtain ⟨A,_,f,_,uf⟩ := (prod.pair u).mp uz.1
    have av := (prod.pair_order_l Z uz.1 zd uf zv).mp uz.2.2
    exact ⟨r,q,A,rq,(read q A).mpr ⟨r,u,f,rq,ru,uf⟩,rt.2.2,((opens.order _ _).mp av.1).2.2⟩
  refine ⟨L,?_,?_,?_,?_,?_,?_,opens.cond Z⟩
  · intro p V lab
    obtain ⟨t,y,s,tp,ty,ys⟩ := (read p V).mp lab
    exact ⟨(lev.domain _ _ tp).2.2.1,(prod.components_l Z (map.domain _ _ ty).2.2.1 ys).1,
      ((levy.order _ _).mp (lev.range _ _ tp).2.2).2.2⟩
  · intro p hp bp
    obtain ⟨t,q,tq,qp⟩ := lev.dense p ⟨hp,not_self hp Z,(levy.order _ _).mpr ⟨hp,hb,bp⟩⟩
    have tf := lev.domain t q tq
    obtain ⟨y,ty⟩ := map.total t tf.1 tf.2.1
    obtain ⟨V,_,s,_,ys⟩ := (prod.pair y).mp (map.domain _ _ ty).2.2.1
    exact ⟨q,V,(read q V).mpr ⟨t,y,s,tq,ty,ys⟩,((levy.order _ _).mp qp).2.2⟩
  · intro p V lab W hw sub
    obtain ⟨t,y,s,tp,ty,ys⟩ := (read p V).mp lab
    obtain ⟨r,q,A,rq,ok,rt,aw⟩ := lift ty ys hw sub
    exact ⟨q,A,ok,((levy.order _ _).mp (lev.mono _ _ _ _ rq tp rt)).2.2,aw⟩
  · intro p V lab q hq pq
    obtain ⟨t,y,s,tp,ty,ys⟩ := (read p V).mp lab
    obtain ⟨r,u,rt,ru,uq⟩ := lev.lower_l (Levy.poset Z levy) hb tp
      ⟨hq,not_self hq Z,(levy.order _ _).mpr ⟨hq,(lev.domain _ _ tp).2.2.1,pq⟩⟩
    obtain ⟨z,A,f,rz,zf',av⟩ := project ty ys rt.1 rt.2.2
    exact ⟨u,A,(read u A).mpr ⟨r,z,f,ru,rz,zf'⟩,((levy.order _ _).mp uq.2.2).2.2,av⟩
  · intro p V q W pv qw cmp
    obtain ⟨t,y,s,tp,ty,ys⟩ := (read p V).mp pv
    obtain ⟨u,z,f,uq,uz,zf'⟩ := (read q W).mp qw
    obtain ⟨r,rt,ru⟩ := lev.compat _ _ _ _ tp uq cmp
    obtain ⟨d,A,v,rd,dv,av⟩ := project ty ys rt.1 rt.2.2
    have hd := (map.domain _ _ rd).2.2.1
    have aw := (prod.pair_order_l Z hd (map.domain _ _ uz).2.2.1 dv zf').mp (map.mono _ _ _ _ rd uz ru)
    obtain ⟨x,hx⟩ := ((opens.carrier _).mp (prod.components_l Z hd dv).1).2
    exact ⟨x,av x hx,((opens.order _ _).mp aw.1).2.2 x hx⟩
  · intro W hw
    obtain ⟨_,_,s,hs,_⟩ := (prod.pair a).mp ha
    obtain ⟨y,ys⟩ := I.total W s
    have yd := (prod.pair y).mpr ⟨W,hw,s,hs,ys⟩
    obtain ⟨r,v,rv,vy⟩ := map.dense y ⟨yd,not_self yd Z,top y yd⟩
    have hrv := map.domain _ _ rv
    obtain ⟨p,rp⟩ := lev.total r hrv.1 hrv.2.1
    obtain ⟨V,_,f,_,vf⟩ := (prod.pair v).mp hrv.2.2.1
    have vw := (prod.pair_order_l Z hrv.2.2.1 yd vf ys).mp vy
    exact ⟨p,V,(read p V).mpr ⟨r,v,f,rp,rv,vf⟩,((opens.order _ _).mp vw.1).2.2⟩

end UltimateL.Intro.WeakCollapse
