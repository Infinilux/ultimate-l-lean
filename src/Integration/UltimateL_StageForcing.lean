import UltimateL_LevyRankBound
import UltimateL_VisibleCollapse
import UltimateL_LevyStageAmbient

/-! # Forcing with the bounded collapse generics visible in the tower

Each condition has a checked tag (height, carrier) and an internal filter.
Genericity is tested against the checked ground power set of the carrier.
-/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
local_alias "Stage" => InitialGeneric c.C c.w c.δ

section Codes
variable {M : Structure.{u}} (zM : M.Models ZF)
local_alias "IM" => kp_pair_l (ZF.modelsKP zM)

set_predicate Descriptor / descriptor_m (ω δ d) in M using zM, zM.1, IM :=
  ⟪∃ α ∈ δ, ∃ K P U D t b, kpair0_sat_l(d,t,b) ∧ kpair0_sat_l(t,α,P) ∧
    kpair0_sat_l(b,U,D) ∧ WeakCollapse.Poset(ω,α,K,P,U) ∧ Formula.satisfies_isPowerSet_iff(D,P)⟫

set_predicate SelectStage / selectStage_m (L p) in M using zM.1 :=
  ⟪∃ d ∈ L, ∃ t b α P U D H, kpair0_sat_l(d,t,b) ∧ kpair0_sat_l(t,α,P) ∧
    kpair0_sat_l(b,U,D) ∧ kpair0_sat_l(p,t,H) ∧ gset_sat_l(P,U,P,D,H)⟫

set_predicate Prolong / prolong_m (p q) in M :=
  ⟪∃ t u α P β Q H G, kpair0_sat_l(p,t,H) ∧ kpair0_sat_l(t,α,P) ∧
    kpair0_sat_l(q,u,G) ∧ kpair0_sat_l(u,β,Q) ∧ β ⊆ α ∧ (∀ x ∈ Q, x ∈ H ↔ x ∈ G)⟫

end Codes

def Code (s : Stage) (p : E.Domain) : Prop :=
  ∃ t H, KPair_d E p t H ∧ KPair_d E t (a.e.map s.height) (a.e.map s.carrier) ∧
    ∀ x, E.mem x H ↔ ∃ y, s.filter y ∧ a.e.map y = x

theorem Visible.code {s : Stage} (v : Visible c w a s) : ∃ p, Code c w a s p := by
  obtain ⟨H,hit⟩ := v
  obtain ⟨t,ht⟩ := J.total (a.e.map s.height) (a.e.map s.carrier)
  obtain ⟨p,hp⟩ := J.total t H
  exact ⟨p,t,H,hp,ht,hit⟩

theorem Code.read {s : Stage} {p t H : E.Domain} (h : Code c w a s p)
    (ph : KPair_d E p t H) (x : c.M.Domain) : E.mem (a.e.map x) H ↔ s.filter x := by
  obtain ⟨u,G,pg,_,hit⟩ := h
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E pg ph
  exact (hit _).trans ⟨fun ⟨_,hy,eq⟩ => a.e.inj eq ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem Code.prolong {s t : Stage} {p q : E.Domain} (hp : Code c w a s p) (hq : Code c w a t q) :
    Prolong p q ↔ InitialGeneric.Extends c.C (s := t) (t := s) := by
  obtain ⟨u,H,pu,uh,_⟩ := id hp
  obtain ⟨v,G,qv,vg,_⟩ := id hq
  have sub := image_subset_iff_l a.e.map a.e.inj a.e.full (a := t.height) (b := s.height)
  have read (x) := (hp.read c w a pu x).symm
  have get (x) := (hq.read c w a qv x).symm
  constructor
  · rintro ⟨u',v',α,P,β,Q,H',G',pu',uh',qv',vg',le,eq⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E pu pu'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E qv qv'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E uh uh'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E vg vg'
    exact ⟨sub.mp le,fun x hx => (get x).trans ((eq _ (a.e.mem.mpr hx)).symm.trans (read x).symm)⟩
  · rintro ⟨le,eq⟩
    refine ⟨u,v,_,_,_,_,H,G,pu,uh,qv,vg,sub.mpr le,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (a.e.full _ _).mp hy
    exact (read x).symm.trans ((eq x hx).symm.trans (get x))


theorem stage_table :
    ∃ L : c.M.Domain, ∀ d, c.M.mem d L ↔ c.M.mem d w.V ∧ Descriptor Z c.w c.δ d := by
  let zf := Z
  let V := w.V
  let δ := c.δ
  let ω := c.w
  obtainₛ L, law := ⟪d ∈ V | Descriptor(ω,δ,d)⟫ using I
  exact ⟨L,law⟩

private theorem generic_congr {M : Structure.{u}} {P U V : M.Domain} {G : M.Domain → Prop}
    (g : Generic_d M P U P G) (eq : ∀ p q, Entry_d M p q U ↔ Entry_d M p q V) :
    Generic_d M P V P G := by
  refine ⟨g.proper,g.inhabited,fun p q hp hq pq => g.upward p q hp hq ((eq p q).mpr pq),?_,?_⟩
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
    exact ⟨r,hr,(eq r p).mp rp,(eq r q).mp rq⟩
  · intro p hp D dense
    apply g.meets p hp D
    intro q hq
    obtain ⟨r,hr,rd⟩ := dense q ⟨hq.1,hq.2.1,(eq q p).mp hq.2.2⟩
    exact ⟨r,⟨hr.1,hr.2.1,(eq r q).mpr hr.2.2⟩,rd⟩


variable {L : c.M.Domain}
    (law : ∀ d, c.M.mem d L ↔ c.M.mem d w.V ∧ Descriptor Z c.w c.δ d)

include law in
theorem decode {p : E.Domain} (ok : SelectStage (a.e.map L) p) :
    ∃ s, Code c w a s p := by
  obtain ⟨d,hd,t,b,α,P,U,D,H,db,tp,bu,ph,g⟩ := ok
  obtain ⟨d₀,hd₀,rfl⟩ := (a.e.full L d).mp hd
  obtain ⟨_,β,hβ,K,Q,V,N,r,j,pair,tag,data,l,pow⟩ := (law d₀).mp hd₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E db (image_kpair_l a.e.map a.e.full pair)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E tp (image_kpair_l a.e.map a.e.full tag)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E bu (image_kpair_l a.e.map a.e.full data)
  have gg := g.ground_l Z ZE.1 a.e.map a.e.inj a.e.full pow
  have ob := (v_ordinal_l I w.rank).mem hβ
  let s : Stage := ⟨β,K,Q,V,⟨l.1,l.2.1,l.2.2⟩,ob,hβ,_,gg⟩
  refine ⟨s,_,H,ph,image_kpair_l a.e.map a.e.full tag,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,_,rfl⟩ := (a.e.full _ _).mp (g.proper x hx).1
    exact ⟨y,hx,rfl⟩
  · exact fun ⟨_,hy,eq⟩ => eq ▸ hy

include law in
theorem encode {p : E.Domain} {s : Stage} (code : Code c w a s p) :
    SelectStage (a.e.map L) p := by
  let zf := Z
  let P := s.carrier
  obtainₛ U,rel,ord := ⟪x,y ∈ P | y ⊆ x⟫ using I
  obtainₛ D,pow := ⟪𝒫(P)⟫
  obtain ⟨r,tag⟩ := I.total s.height P
  obtain ⟨j,data⟩ := I.total U D
  obtain ⟨d,pair⟩ := I.total r j
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have ps := carrier_mem_rank c.C s.levy w.rank lim s.below (hw.eq_l Z.1 c.omega ▸ wd)
  have us := v_relation_mem_l I w.rank lim ps (F := U) (fun z hz => by
    obtain ⟨x,y,xy⟩ := rel.1 z hz
    have edge : Entry_d c.M x y U := ⟨z,xy,hz⟩
    have h := (ord x y).mp edge
    exact ⟨x,h.1,y,h.2.1,xy⟩)
  have rs := ZF.v_kpair_mem_l Z lim w.rank (ZF.v_ordinal_mem_l I Z w.rank s.below) ps tag
  have js := ZF.v_kpair_mem_l Z lim w.rank us (v_power_mem_l I w.rank lim ps pow) data
  have hd := (law d).mpr ⟨ZF.v_kpair_mem_l Z lim w.rank rs js pair,
    s.height,s.below,s.coord,P,U,D,r,j,pair,tag,data,⟨s.levy.positions,s.levy.conditions,ord⟩,pow⟩
  have g := generic_congr s.generic (fun x y => (s.levy.order x y).trans (ord x y).symm)
  obtain ⟨t,H,ph,th,hit⟩ := code
  have eq := kpair_unique_l E ZE.1 th (image_kpair_l a.e.map a.e.full tag)
  subst t
  exact ⟨a.e.map d,a.e.mem.mpr hd,_,_,_,_,_,_,H,image_kpair_l a.e.map a.e.full pair,
    th,image_kpair_l a.e.map a.e.full data,ph,image_gset_l Z ZE.1 a.e.map a.e.inj a.e.full g hit⟩


theorem Code.visible {p : E.Domain} {s : Stage} (h : Code c w a s p) : Visible c w a s := by
  obtain ⟨_,H,_,_,hit⟩ := h
  exact ⟨H,hit⟩

/-- Actual forcing in the tower. The description of membership by
external stages follows from Separation and the ground generic test. -/
theorem stage_forcing :
    ∃ T U : E.Domain, Cond_order_d E T U T ∧
      (∀ p, E.mem p T ↔ ∃ s, Code c w a s p) ∧
      (∀ p q, Entry_d E p q U ↔ E.mem p T ∧ E.mem q T ∧ Prolong p q) := by
  let zf := ZE
  obtain ⟨L₀,table⟩ := stage_table c w
  let V := a.e.map w.V
  let R := a.e.map L₀
  obtainₛ D,pow := ⟪𝒫(V)⟫
  obtainₛ W,prod := ⟪V × D⟫ using J
  obtainₛ T,lawT := ⟪p ∈ W | SelectStage(R,p)⟫
  obtainₛ U,_rel,lawU := ⟪p,q ∈ T | Prolong(p,q)⟫ using J
  have law (p) : E.mem p T ↔ ∃ s, Code c w a s p := by
    rw [lawT]
    refine ⟨fun h => decode c w a table h.2,?_⟩
    rintro ⟨s,code⟩
    refine ⟨?_,encode c w a table code⟩
    obtain ⟨t,H,ph,th,hit⟩ := code
    obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
    have lim := reg.isLimitOrdinal
    have ps := carrier_mem_rank c.C s.levy w.rank lim s.below (hw.eq_l Z.1 c.omega ▸ wd)
    obtain ⟨r,tag⟩ := I.total s.height s.carrier
    have eq := kpair_unique_l E ZE.1 th (image_kpair_l a.e.map a.e.full tag)
    have rs := ZF.v_kpair_mem_l Z lim w.rank (ZF.v_ordinal_mem_l I Z w.rank s.below) ps tag
    refine (prod p).mpr ⟨t,eq.symm ▸ a.e.mem.mpr rs,H,(pow H).mpr ?_,ph⟩
    intro x hx
    obtain ⟨q,hq,rfl⟩ := (hit x).mp hx
    exact a.e.mem.mpr (v_transitive_l I w.rank _ ps _ (s.generic.proper _ hq).1)
  refine ⟨T,U,⟨?_,?_,?_⟩,law,lawU⟩
  · intro p hp
    obtain ⟨s,h⟩ := (law p).mp hp
    exact (lawU p p).mpr ⟨hp,hp,(h.prolong c w a h).mpr ⟨fun _ h => h,fun _ _ => Iff.rfl⟩⟩
  · intro p q r hp hq hr pq qr
    obtain ⟨s,hs⟩ := (law p).mp hp
    obtain ⟨t,ht⟩ := (law q).mp hq
    obtain ⟨u,hu⟩ := (law r).mp hr
    exact (lawU p r).mpr ⟨hp,hr,(hs.prolong c w a hu).mpr (InitialGeneric.Extends.trans c.C
      ((ht.prolong c w a hu).mp ((lawU q r).mp qr).2.2)
      ((hs.prolong c w a ht).mp ((lawU p q).mp pq).2.2))⟩
  · intro p _ edge
    exact (KP.mem_irrefl_d (ZF.modelsKP ZE) T ((lawU p T).mp edge).2.1).elim

end UltimateL.Sealing.Levy
