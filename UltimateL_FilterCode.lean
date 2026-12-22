import UltimateL_FilterTrees

/-!
# A single alphabet for all names of reals, for one forcing

An ordinal enumerates pairs (v,p) where p is a condition and v is any
table of potential digit decisions. Refinement stays in one table and
refines the condition. The code is independent of a chosen generic.
We prove that each real of an extension is read by the lift of its
actual generic to the component for its associated table.
-/
namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}


variable {P U K W Q J : M.Domain}

set_predicate Label / label_m (J h v p) in M :=
  ⟪∃ t, kpair0_sat_l(t,v,p) ∧ rd_entry0_sat_l(h,t,J)⟫

structure Codes (P U K W Q H J L N : M.Domain) : Prop where
  slots : ∀ d p, M.mem d K → M.mem p P → ∀ a, KPair_d M a d p → M.mem a W
  pool : ∀ v, M.mem v Q ↔ M.MemberSubset v W
  ord : M.IsOrdinal H
  onto : ∀ v, M.mem v Q → ∀ p, M.mem p P → ∃ h, M.mem h H ∧ Label (M := M) J h v p
  total : ∀ h, M.mem h H → ∃ v, M.mem v Q ∧ ∃ p, M.mem p P ∧ Label (M := M) J h v p
  uniq : ∀ {h v p v' p'}, Label (M := M) J h v p → Label (M := M) J h v' p' → v = v' ∧ p = p'
  rel : ∀ p, M.mem p L → ∃ a b, KPair_d M p a b
  le : ∀ h k, Rd_entry_d (M := M) h k L ↔ M.mem h H ∧ M.mem k H ∧
    ∃ v p q, Label (M := M) J h v p ∧ Label (M := M) J k v q ∧ Entry_d M p q U
  digit : ∀ h d, Rd_entry_d (M := M) h d N ↔ M.mem h H ∧ M.mem d K ∧
    ∃ v p, Label (M := M) J h v p ∧ Rd_entry_d (M := M) d p v

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem codes_exists (C : M.Models ZFC) (P U w : M.Domain) :
    ∃ K W Q H J L N, M.IsCartesianProduct I K w w ∧ Codes (M := M) P U K W Q H J L N := by
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨W,hW⟩ := ZF.exists_cartesianProduct Z I K P
  obtain ⟨Q,hQ⟩ := ZF.exists_powerSet Z W
  obtain ⟨B,hB⟩ := ZF.exists_cartesianProduct Z I Q P
  obtain ⟨H,J,ord,fn,surj⟩ := ZFC.ordinal_enum_l C I B
  obtainₛ L,rel,hL := ⟪h,k ∈ H | ∃ v p q, Label(J,h,v,p) ∧ Label(J,k,v,q) ∧
    rd_entry0_sat_l(p,q,U)⟫ using (I)
  obtain ⟨A',hA⟩ := ZF.exists_cartesianProduct Z I H K
  obtainₛ N,hN := ⟪a ∈ A' | ∃ h d v p, kpair0_sat_l(a,h,d) ∧ Label(J,h,v,p) ∧
    rd_entry0_sat_l(d,p,v)⟫
  refine ⟨K,W,Q,H,J,L,N,hK,
    fun d p hd hp a pair => (hW a).mpr ⟨d,hd,p,hp,pair⟩,hQ,ord,?_,?_,?_,rel.1,hL,?_⟩
  · intro v hv p hp
    obtain ⟨t,code⟩ := I.total v p
    obtain ⟨h,hh,e⟩ := surj t ((hB t).mpr ⟨v,hv,p,hp,code⟩)
    exact ⟨h,hh,t,code,e⟩
  · intro h hh
    obtain ⟨t,ht,e⟩ := fn.2.2 h hh
    obtain ⟨v,hv,p,hp,code⟩ := (hB t).mp ht
    exact ⟨v,hv,p,hp,t,code,e⟩
  · rintro h v p z r ⟨a,ca,ha⟩ ⟨b,cb,hb⟩
    have := fn.1.2 _ _ _ ha hb
    subst b
    exact I.injective ca cb
  · intro h d
    constructor
    · rintro ⟨a,code,ha⟩
      obtain ⟨aA,h',d',v,p,k,label,val⟩ := (hN a).mp ha
      obtain ⟨j,hj,e,he,pair⟩ := (hA a).mp aA
      obtain ⟨rfl,rfl⟩ := I.injective code k
      obtain ⟨rfl,rfl⟩ := I.injective code pair
      exact ⟨hj,he,v,p,label,val⟩
    · rintro ⟨hh,hd,v,p,label,val⟩
      obtain ⟨a,pair⟩ := I.total h d
      exact ⟨a,pair,(hN a).mpr ⟨(hA a).mpr ⟨h,hh,d,hd,pair⟩,h,d,v,p,pair,label,val⟩⟩

variable (c : Codes (M := M) P U K W Q H J L N)
    (ord : Cond_order_d M P U P)
include c

theorem Codes.bounds {h v p} (hh : M.mem h H) (label : Label (M := M) J h v p) :
    M.mem v Q ∧ M.mem p P := by
  obtain ⟨u,hu,a,ha,lab⟩ := c.total h hh
  obtain ⟨rfl,rfl⟩ := c.uniq label lab
  exact ⟨hu,ha⟩

theorem Codes.refines' {h k v p} (lab : Label (M := M) J h v p)
    (kh : Rd_entry_d (M := M) k h L) :
    ∃ a, M.mem a P ∧ Label (M := M) J k v a ∧ Entry_d M a p U := by
  obtain ⟨hk,_,u,a,b,ka,hb,ab⟩ := (c.le k h).mp kh
  obtain ⟨rfl,rfl⟩ := c.uniq lab hb
  exact ⟨a,(c.bounds hk ka).2,ka,ab⟩

include ord in
theorem Codes.order : Refines (M := M) H L where
  refl h hh := by
    obtain ⟨v,_,p,hp,label⟩ := c.total h hh
    exact (c.le _ _).mpr ⟨hh,hh,v,p,p,label,label,ord.refl p hp⟩
  trans := by
    intro h k a hk ka
    obtain ⟨hh,kk,v,p,q,hp,kq,pq⟩ := (c.le h k).mp hk
    obtain ⟨_,aa,u,b,t,kb,at',bt⟩ := (c.le k a).mp ka
    obtain ⟨rfl,rfl⟩ := c.uniq kq kb
    exact (c.le _ _).mpr ⟨hh,aa,v,p,t,hp,at',ord.trans p q t
      (c.bounds hh hp).2 (c.bounds kk kq).2 (c.bounds aa at').2 pq bt⟩

/-- A dense set below the component has to be met; we will only need
globally dense sets associated to the two topological decisions. -/
def Hits (H L : M.Domain) (J₀ : M.Domain → Prop) : Prop :=
  ∀ D, (∀ h, M.mem h H → ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧ M.mem k D) →
    ∃ h, J₀ h ∧ M.mem h D

def Lift (H J v : M.Domain) (G : M.Domain → Prop) (h : M.Domain) : Prop :=
  M.mem h H ∧ ∃ p, G p ∧ Label (M := M) J h v p

variable {G} (g : Generic_d M P U P G)
    {v : M.Domain} (hv : M.mem v Q)
include g hv

include Z in
theorem Codes.hits : Hits (M := M) H L (Lift (M := M) H J v G) := by
  intro D dense
  obtainₛ A',hA := ⟪p ∈ P | ∃ h ∈ H, h ∈ D ∧ Label(J,h,v,p)⟫
  obtain ⟨p,gp⟩ := g.inhabited
  have den : Dense_d M P U P (fun q => M.mem q A') p := by
    rintro q ⟨hq,_⟩
    obtain ⟨h,hh,lab⟩ := c.onto _ hv _ hq
    obtain ⟨k,hk,kh,kd⟩ := dense _ hh
    obtain ⟨a,ha,ka,aq⟩ := c.refines' lab kh
    exact ⟨a,⟨ha,fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ ha),aq⟩,
      (hA a).mpr ⟨ha,k,hk,kd,ka⟩⟩
  obtain ⟨q,gq,hq⟩ := g.meets p gp A' den
  obtain ⟨_,h,hh,hd,lab⟩ := (hA q).mp hq
  exact ⟨h,⟨hh,q,gq,lab⟩,hd⟩

omit hv in
theorem Codes.lift_up {h k} (hh : Lift (M := M) H J v G h)
    (hk : M.mem k H) (le : Rd_entry_d (M := M) h k L) : Lift (M := M) H J v G k := by
  obtain ⟨_,p,gp,lab⟩ := hh
  obtain ⟨_,_,u,a,b,ha,kb,ab⟩ := (c.le h k).mp le
  obtain ⟨rfl,rfl⟩ := c.uniq lab ha
  exact ⟨hk,b,g.upward _ _ gp (c.bounds hk kb).2 ab,kb⟩

theorem Codes.lift_meet {h k} (hh : Lift (M := M) H J v G h)
    (hk : Lift (M := M) H J v G k) : ∃ a,
      Lift (M := M) H J v G a ∧ Rd_entry_d (M := M) a h L ∧ Rd_entry_d (M := M) a k L := by
  obtain ⟨hh,p,gp,hp⟩ := hh
  obtain ⟨hk,q,gq,kq⟩ := hk
  obtain ⟨r,gr,rp,rq⟩ := g.directed _ _ gp gq
  obtain ⟨a,ha,ar⟩ := c.onto _ hv _ (g.proper _ gr).1
  exact ⟨a,⟨ha,r,gr,ar⟩,(c.le _ _).mpr ⟨ha,hh,v,r,p,ar,hp,rp⟩,
    (c.le _ _).mpr ⟨ha,hk,v,r,q,ar,kq,rq⟩⟩

section RealName
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g
local_alias "I'" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) {b : M.Domain} (gb : G b)
    (check : ∀ a t, Check_d M b a t → Qval_d M P U P G t (e.map a))

omit hv in
include ord check gb in
theorem Codes.real_table (slots : M.IsCartesianProduct I K w w) (r : E.Domain) :
    ∃ u, M.mem u Q ∧ ∀ i, M.mem i w → ∀ j, M.mem j w →
      (Rd_entry_d (M := E) (e.map i) (e.map j) r ↔
        ∃ h, Lift (M := M) H J u G h ∧ Digit (M := M) N h i j) := by
  obtain ⟨t,_,val⟩ := value_name_l r
  obtainₛ u,hu := ⟪a ∈ W | ∃ d p s, kpair0_sat_l(a,d,p) ∧ check_sat_l(b,d,s) ∧
    mem_force_sat_l(P,U,P,p,s,t)⟫
  have pool := (c.pool u).mpr (fun a ha => ((hu a).mp ha).1)
  refine ⟨u,pool,?_⟩
  intro i hi j hj
  constructor
  · rintro ⟨y,code,yr⟩
    obtain ⟨d,pair⟩ := I.total i j
    have dk := (slots d).mpr ⟨i,hi,j,hj,pair⟩
    have ey : e.map d = y := I'.unique (image_kpair_l e.map e.full pair) code
    subst y
    obtain ⟨s,cs,_⟩ := zf_check_l M Z (g.proper _ gb).1 d
    obtain ⟨p,gp,force⟩ := (qval_mem_forcing_l ord Z g (check d s cs) val).mpr yr
    obtain ⟨h,hh,lab⟩ := c.onto _ pool _ (g.proper _ gp).1
    obtain ⟨a,ap⟩ := I.total d p
    have au := (hu a).mpr ⟨c.slots d p dk (g.proper _ gp).1 a ap,d,p,s,ap,cs,force⟩
    exact ⟨h,⟨hh,p,gp,lab⟩,d,pair,(c.digit h d).mpr ⟨hh,dk,u,p,lab,a,ap,au⟩⟩
  · rintro ⟨h,⟨_,p,gp,lab⟩,d,pair,hd⟩
    obtain ⟨_,_,u',p',code,a,ap,au⟩ := (c.digit h d).mp hd
    obtain ⟨rfl,rfl⟩ := c.uniq lab code
    obtain ⟨_,d',p',s,dp,cs,force⟩ := (hu a).mp au
    obtain ⟨rfl,rfl⟩ := I.injective ap dp
    exact ⟨e.map d,image_kpair_l e.map e.full pair,
      (qval_mem_forcing_l ord Z g (check d s cs) val).mp ⟨p,gp,force⟩⟩

omit hv in
include ord in
theorem Codes.reading {r : E.Domain} (vv : M.mem v Q)
    (fn : Fn0_d (M := E) (e.map w) (e.map w) r)
    (table : ∀ i, M.mem i w → ∀ j, M.mem j w →
      (Rd_entry_d (M := E) (e.map i) (e.map j) r ↔
        ∃ h, Lift (M := M) H J v G h ∧ Digit (M := M) N h i j)) :
    ReadingFilter (M := M) w H L N (Lift (M := M) H J v G) := by
  refine ⟨fun _ h => h.1,?_,fun _ hh _ hk => c.lift_up g hh hk,
    fun _ hh _ hk => c.lift_meet g vv hh hk,?_⟩
  · obtain ⟨p,gp⟩ := g.inhabited
    obtain ⟨h,hh,lab⟩ := c.onto _ vv _ (g.proper _ gp).1
    exact ⟨h,hh,p,gp,lab⟩
  · rintro h hh i hi j hj k hk ⟨a,ha,ha',ad⟩ ⟨z,hz,hz',zd⟩
    have ij := (table _ hi _ hj).mpr ⟨a,c.lift_up g hh ha ha',ad⟩
    have ik := (table _ hi _ hk).mpr ⟨z,c.lift_up g hh hz hz',zd⟩
    have jk := e.inj ((fn0_function_l (ZF.modelsKP ZE) fn).1.2 _ _ _ ij ik)
    subst k
    exact fun _ => Iff.rfl

omit c hv in
include ord gb check in
theorem lift_set (u : M.Domain) :
    ∃ V : E.Domain, ∀ z, E.mem z V ↔ ∃ h, Lift (M := M) H J u G h ∧ e.map h = z := by
  obtain ⟨n,hn,entries⟩ := generic_name_l Z (g.proper b gb).1
  obtain ⟨B,nb⟩ := name_value_l (R := U) (z := P) (U := G) hn
  have setG (y : E.Domain) : E.mem y B ↔ ∃ p, G p ∧ e.map p = y := by
    constructor
    · intro hy
      obtain ⟨s,a,sa,ga,sy⟩ := (qval_mem_l ord Z g nb).mp hy
      exact ⟨a,ga,qval_unique_l (check a s ((entries s a).mp sa).2) sy⟩
    · rintro ⟨a,ga,rfl⟩
      obtain ⟨s,cs,_⟩ := zf_check_l M Z (g.proper b gb).1 a
      exact (qval_mem_l ord Z g nb).mpr
        ⟨s,a,(entries s a).mpr ⟨(g.proper a ga).1,cs⟩,ga,check a s cs⟩
  have lab (h p : M.Domain) :
      Label (M := E) (e.map J) (e.map h) (e.map u) (e.map p) ↔ Label (M := M) J h u p := by
    have rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1
    constructor
    · rintro ⟨y,pair,hy⟩
      obtain ⟨t,tp⟩ := I.total u p
      have : e.map t = y := I'.unique (image_kpair_l e.map e.full tp) pair
      subst y
      exact ⟨t,tp,(rd h t J).mpr hy⟩
    · rintro ⟨t,tp,ht⟩
      exact ⟨e.map t,image_kpair_l e.map e.full tp,(rd _ _ _).mp ht⟩
  have zf := ZE
  let H' := e.map H
  let J' := e.map J
  let u' := e.map u
  obtainₛ V,hV := ⟪h ∈ H' | ∃ p ∈ B, Label(J',h,u',p)⟫
  refine ⟨V,fun y => (hV y).trans ⟨?_,?_⟩⟩
  · rintro ⟨yh,p',hp',label⟩
    obtain ⟨h,hh,rfl⟩ := (e.full H y).mp yh
    obtain ⟨p,gp,rfl⟩ := (setG p').mp hp'
    exact ⟨h,⟨hh,p,gp,(lab h p).mp label⟩,rfl⟩
  · rintro ⟨h,⟨hh,p,gp,label⟩,rfl⟩
    exact ⟨(e.full H _).mpr ⟨h,hh,rfl⟩,e.map p,(setG _).mpr ⟨p,gp,rfl⟩,(lab _ _).mpr label⟩

end RealName

end UltimateL.Sealing.FMW
