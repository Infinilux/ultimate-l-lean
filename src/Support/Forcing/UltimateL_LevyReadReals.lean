import UltimateL_LevyInitialSegments
import UltimateL_TowerCut
import UltimateL_LevyJointCode
import YesMetaZFC.Model.Forcing.Boolean.QuotientLift
import YesMetaZFC.SetTheory.Card.PowerBound

/-! # Read the collapse's real graphs without a common outer model

The stage construction supplies the bounded generic fragments. Each
resulting real is then reconstructed as a literal graph on the checked
coordinates in the tower extension, including its nonstandard natural
numbers. Neither ambient comparison maps nor external well-foundedness
are needed for this direction.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
section GraphTransfer
variable {M D : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U X : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g

include ord g in
/-- Reconstruct one selected graph using its bounded checked table and
one actual trace in the target model. No trace at any other rank is
needed for this statement. -/
theorem transfer_table_by_graph (e : FullMap M E) (ZD : D.Models ZF) (f : FullMap M D)
    {a : E.Domain} (fn : Fn0_d (e.map w) (e.map X) a)
    {W Y T : M.Domain}
    (read : ∀ z, E.mem z a ↔ ∃ p t, G p ∧ M.mem p W ∧ M.mem t Y ∧
      Entry_d M p t T ∧ e.map t = z)
    {H : D.Domain} (hH : ∀ p, M.mem p W → (D.mem (f.map p) H ↔ G p)) :
    ∃ b, Fn0_d (f.map w) (f.map X) b ∧ Fn_read_d e.map f.map b a := by
  let Y' := f.map Y
  let W' := f.map W
  let T' := f.map T
  obtainₛ b,hb := ⟪z ∈ Y' | ∃ p ∈ W', p ∈ H ∧ entry_sat_l(p,z,T')⟫
  have image := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1
  have back (y : D.Domain) (hy : D.mem y b) : ∃ t, E.mem (e.map t) a ∧ f.map t = y := by
    obtain ⟨ty,z,zw,zh,zt⟩ := (hb y).mp hy
    obtain ⟨t,tY,rfl⟩ := (f.full Y y).mp ty
    obtain ⟨p,pW,rfl⟩ := (f.full W z).mp zw
    exact ⟨t,(read _).mpr ⟨p,t,(hH p pW).mp zh,pW,tY,(image _ _ _).mpr zt,rfl⟩,rfl⟩
  have mem (t : M.Domain) : E.mem (e.map t) a ↔ D.mem (f.map t) b := by
    constructor
    · intro ht
      obtain ⟨p,t',gp,pw,ty,pt,eq⟩ := (read _).mp ht
      have eq' := e.inj eq
      subst t'
      exact (hb _).mpr ⟨f.mem.mpr ty,f.map p,f.mem.mpr pw,(hH p pw).mpr gp,(image _ _ _).mp pt⟩
    · intro ht
      obtain ⟨t',hm,eq⟩ := back _ ht
      exact (f.inj eq) ▸ hm
  have es (i y : M.Domain) :
      Entry_d E (e.map i) (e.map y) a ↔ Entry_d D (f.map i) (f.map y) b := by
    obtain ⟨t,it⟩ := I.total i y
    have et := image_kpair_l e.map e.full it
    have ft := image_kpair_l f.map f.full it
    constructor
    · rintro ⟨u,iu,hu⟩
      exact ⟨f.map t,ft,(mem t).mp (kpair_unique_l E ZE.1 iu et ▸ hu)⟩
    · rintro ⟨u,iu,hu⟩
      exact ⟨e.map t,et,(mem t).mpr (kpair_unique_l D ZD.1 iu ft ▸ hu)⟩
  refine ⟨b,⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨t,ta,rfl⟩ := back y hy
    obtain ⟨i,iw,v,vX,pr⟩ := fn.1 (e.map t) ta
    obtain ⟨i,hi,rfl⟩ := (e.full _ _).mp iw
    obtain ⟨v,hv,rfl⟩ := (e.full _ _).mp vX
    have org := (image_kpair_iff_l (ZF.modelsKP Z) ZE.1 e.map e.inj e.full).mpr pr
    exact ⟨f.map i,f.mem.mpr hi,f.map v,f.mem.mpr hv,image_kpair_l f.map f.full org⟩
  · intro i iw
    obtain ⟨i,hi,rfl⟩ := (f.full _ _).mp iw
    obtain ⟨y,yX,edge⟩ := fn.2.1 (e.map i) (e.mem.mpr hi)
    obtain ⟨y,hy,rfl⟩ := (e.full _ _).mp yX
    exact ⟨f.map y,f.mem.mpr hy,(es i y).mp edge⟩
  · intro i iw x xX y yX ix iy
    obtain ⟨i,hi,rfl⟩ := (f.full _ _).mp iw
    obtain ⟨x,hx,rfl⟩ := (f.full _ _).mp xX
    obtain ⟨y,hy,rfl⟩ := (f.full _ _).mp yX
    exact congrArg f.map (e.inj (fn.2.2 _ (e.mem.mpr hi) _ (e.mem.mpr hx) _
      (e.mem.mpr hy) ((es i x).mpr ix) ((es i y).mpr iy)))
  · intro i y
    constructor
    · intro edge
      obtain ⟨i,_,rfl⟩ := (e.full _ _).mp (fn.bound_l edge).1
      obtain ⟨y,_,rfl⟩ := (e.full _ _).mp (fn.bound_l edge).2
      exact ⟨i,y,rfl,rfl,(es i y).mp edge⟩
    · rintro ⟨i,y,rfl,rfl,edge⟩
      exact (es i y).mpr edge

include ord g in
/-- The bounded witness graph is read using the same old argument and
value in the two structures, without testing equality of their elements
in a third structure. -/
theorem BoundedHits.transfer_by_graph (e : FullMap M E)
    (ground : ∀ x, Gval_d M P U P G x (e.map x))
    (bounded : BoundedHits C w δ P U G) (ZD : D.Models ZF) (f : FullMap M D)
    (keep : Keeps C δ G f) {a : E.Domain} (fn : Fn0_d (e.map w) (e.map X) a) :
    ∃ b, Fn0_d (f.map w) (f.map X) b ∧ Fn_read_d e.map f.map b a := by
  obtain ⟨β,W,Y,T,low,rank,read⟩ := bounded.read C ord g e ground fn
  obtain ⟨H,hH⟩ := keep β W low rank
  exact transfer_table_by_graph C ord g e ZD f fn read hH

/-- Assembled Lévy generics with visible initial pieces introduce no real
graph absent from the given ZF model, regardless of its external
well-foundedness. The reverse real inclusion is not included here. -/
theorem Levy.collapse_no_extra_reals_of_stage_extension (c : Context.{u}) (w₀ : Window c)
    {D : Structure.{u}} (ZD : D.Models ZF) (e : FullMap c.M D)
    (ready : Levy.InitialGeneric c.C c.w c.δ → Prop)
    (s₀ : Levy.InitialGeneric c.C c.w c.δ) (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, c.M.mem β c.δ → ∃ t, ready t ∧ c.M.mem β t.height ∧
      Levy.InitialGeneric.Extends c.C (s := s) (t := t))
    (seen : ∀ s, ready s → ∃ a, ∀ p, D.mem (e.map p) a ↔ s.filter p) :
    ∃ h : Collapse c, ∃ k : FullMap c.M (Collapse.extension c h),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
      ∀ a, Fn0_d (k.map c.w) (k.map c.w) a →
        ∃ b, Fn0_d (e.map c.w) (e.map c.w) b ∧ Fn_read_d k.map e.map b a := by
  obtain ⟨h,keep⟩ := Levy.collapse_of_stage_extension c w₀ e ready s₀ hs₀ next seen
  let Zc := ZFC.models_zf_l c.C
  let o := Levy.poset Zc h.levy
  obtain ⟨k,ground⟩ := check_map Zc o h.generic
  refine ⟨h,k,ground,fun a fa => ?_⟩
  have hits := Levy.bounded_hits c.C c.omega h.levy c.woodin w₀.rank h.generic
  exact BoundedHits.transfer_by_graph c.C o h.generic k ground hits ZD e keep fa

#print axioms BoundedHits.transfer_by_graph
#print axioms Levy.collapse_no_extra_reals_of_stage_extension


end GraphTransfer

section VisibleGeneric
variable {M : Structure.{u}} (Z : M.Models ZF)
    {P U Q S : M.Domain} {G H : M.Domain → Prop}
    (big : Cond_order_d M P U P) (small : Cond_order_d M Q S Q)
    (g : Generic_d M P U P G) (h : Generic_d M Q S Q H)
local_alias "B" => extension_l M Z P U P G
local_alias "L" => extension_l M Z Q S Q H
include big small g h

/-- A genuinely visible ground-generic filter determines an actual
Boolean quotient of the big extension. The quotient carrier uses only
checked subsets of the big forcing, and the actual quotient filter is
itself visible in the big extension on the same checked coordinates. -/
theorem visible_generic_quotient (e : FullMap M B)
    (eg : ∀ x, Gval_d M P U P G x (e.map x))
    {Y : B.Domain} (read : ∀ y, B.mem y Y ↔ ∃ p, H p ∧ e.map p = y) :
    ∃ k : FullMap M L, (∀ x, Gval_d M Q S Q H x (k.map x)) ∧
      ∃ (D T : L.Domain) (V : L.Domain → Prop)
        (_order : Cond_order_d L D T D) (_gen : Generic_d L D T D V),
        (∃ b, V b ∧ ∀ q, L.mem q D → Entry_d L q b T) ∧
        (∃ Power, M.IsPowerSetOf Power P ∧ L.MemberSubset D (k.map Power)) ∧
        (∃ Y, ∀ y, B.mem y Y ↔ ∃ x, V (k.map x) ∧ e.map x = y) ∧
        Miso_over_d B (extension_l L (preserves_zf_l small Z h) D T D V)
          (Gval_d M P U P G) (fun x => Gval_d L D T D V (k.map x)) := by
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨e',checks,_,_⟩ := check_map_l big Z g gb
  have eqe : e' = e.map := funext fun x => (gval_check_map_l big Z g gb e' checks x _).mp (eg x)
  subst e'
  have read' (p : M.Domain) : B.mem (e.map p) Y ↔ H p :=
    (read _).trans ⟨fun ⟨q,hq,eq⟩ => e.inj eq ▸ hq,fun hp => ⟨p,hp,rfl⟩⟩
  have sm' : Generic_d M Q S Q (fun p => B.mem (e.map p) Y) := by
    have eq : (fun p => B.mem (e.map p) Y) = H := funext fun p => propext (read' p)
    exact eq.symm ▸ h
  have sub : ∀ y, B.mem y Y → B.mem y (e.map Q) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (read y).mp hy
    exact e.mem.mpr (h.proper p hp).1
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z Q
  obtain ⟨τ,_,val⟩ := value_name_l Y
  obtain ⟨p,gp,pb,name⟩ := gn_of_value_l Z big (𝒟 := D) g gb val e.map e.inj e.full checks sm' sub
  obtain ⟨K,T,z,C,A,V,d,F,obj⟩ := nh_exists_l Z big small (g.proper b gb).1
    (g.proper p gp).1 (g.proper p gp).2 pb pow name
  obtain ⟨H',sm,original,AA,J,_,_,_,_,_,_,PP,_,_,c,hc,j,ji,jf,jc,Dq,qread,_,_,gQ,Γ,_,_,_,ξ,ν,_,_,_,
    b',W,C',S',J',_,_,_,edges,oJ',gJ',_,_,f,_,_,_,_,iso⟩ := obj.quotient_l Z g gp
  have eqH : H' = H := by
    funext x
    apply propext
    rw [original,←read' x]
    constructor
    · rintro ⟨t,ht,force⟩
      exact (qval_mem_forcing_l big Z g (checks x t ht) val).mp force
    · intro hm
      obtain ⟨t,ht,_,_⟩ := zf_check_l M Z (g.proper b gb).1 x
      exact ⟨t,ht,(qval_mem_forcing_l big Z g (checks x t ht) val).mpr hm⟩
  subst H'
  let k : FullMap M L := ⟨j,ji,jf⟩
  have kg x : Gval_d M Q S Q H x (k.map x) := by
    obtain ⟨t,ht,_,_⟩ := zf_check_l M Z (h.proper c hc).1 x
    exact ⟨c,t,hc,ht,jc x t ht⟩
  let Vq := Qgeneric_d j (fun X => M.mem X A ∧ ∃ x, G x ∧ M.mem x X)
  have coneA : M.mem C A := (obj.localFamily C).mpr ⟨obj.cone,fun _ h => h⟩
  have hitTop : Vq (k.map C) := ⟨C,⟨coneA,p,gp,obj.point⟩,rfl⟩
  have top : ∀ x, L.mem x Dq → Entry_d L x (k.map C) J' := by
    intro x hx
    obtain ⟨X,hX,_,rfl,_⟩ := (qread x).mp hx
    have le := (obj.localOrder X C hX coneA).mpr ((obj.localFamily X).mp hX).2
    have image := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z))
      (preserves_zf_l small Z h).1
    exact (edges _ _).mpr ⟨hx,(gJ'.proper _ hitTop).1,(image _ _ _).mp le⟩
  obtain ⟨Power,powP⟩ := ZF.exists_powerSet Z P
  have bounded : L.MemberSubset Dq (k.map Power) := by
    intro x hx
    obtain ⟨q,hq,_,rfl,_⟩ := (qread x).mp hx
    have ro : Ropen_d P U P q := ((obj.localFamily q).mp hq).1
    exact k.mem.mpr ((powP q).mpr (fun p hp => (ro.1 p hp).1))
  have ZB := preserves_zf_l big Z g
  obtain ⟨HG,hitG,_⟩ := g.value_set_l Z big e.map eg
  let E := e.map A
  obtainₛ TV,tv := ⟪x ∈ E | ∃ p ∈ HG, p ∈ x⟫
  have visible y : B.mem y TV ↔ ∃ X, Vq (k.map X) ∧ e.map X = y := by
    constructor
    · intro hy
      obtain ⟨yA,p,pG,py⟩ := (tv y).mp hy
      obtain ⟨X,XA,rfl⟩ := (e.full _ _).mp yA
      obtain ⟨q,gq,rfl⟩ := (hitG _).mp pG
      exact ⟨X,⟨X,⟨XA,q,gq,e.mem.mp py⟩,rfl⟩,rfl⟩
    · rintro ⟨X,⟨X',⟨XA,q,gq,qX⟩,eq⟩,rfl⟩
      have ee := ji eq
      subst X'
      exact (tv _).mpr ⟨e.mem.mpr XA,e.map q,(hitG _).mpr ⟨q,gq,rfl⟩,e.mem.mpr qX⟩
  exact ⟨k,kg,Dq,J',Vq,oJ',gJ',⟨_,hitTop,top⟩,⟨Power,powP,bounded⟩,⟨TV,visible⟩,iso⟩

/-- The ambient actual extension contains the extension of any visible
ground-generic filter. The Boolean quotient theorem applies to a name
of the filter itself, so no external well-foundedness of names enters. -/
theorem visible_generic_full_map (e : FullMap M B)
    (eg : ∀ x, Gval_d M P U P G x (e.map x))
    {Y : B.Domain} (read : ∀ y, B.mem y Y ↔ ∃ p, H p ∧ e.map p = y) :
    ∃ k : FullMap M L, (∀ x, Gval_d M Q S Q H x (k.map x)) ∧
      ∃ i : FullMap L B, ∀ x, i.map (k.map x) = e.map x := by
  obtain ⟨k,kg,D,T,V,Oq,gq,_,_,_,iso⟩ := visible_generic_quotient Z big small g h e eg read
  let lZ := preserves_zf_l small Z h
  obtain ⟨m,mg⟩ := check_map lZ Oq gq
  obtain ⟨back,bmem,binj,bonto,bover⟩ := iso.symm_l
  let backFull := FullMap.mk back binj (fun x y => ⟨fun hy => by
    obtain ⟨v,hv⟩ := bonto y
    exact ⟨v,(bmem v x).mpr (hv.symm ▸ hy),hv⟩,
    fun ⟨v,hv,eq⟩ => eq ▸ (bmem v x).mp hv⟩)
  let i := m.composed backFull
  refine ⟨k,kg,i,fun x => ?_⟩
  exact ((bover x (m.map (k.map x))).mp (mg (k.map x))).unique_l big Z g (eg x)

end VisibleGeneric

section CutCapture
variable (c : Context.{u}) (w₀ : Window c)
local_alias "Zc" => ZFC.models_zf_l c.C
local_alias "Ic" => pairs c.C
local_alias "Ec" => extension_l c.M Zc w₀.P w₀.U w₀.P w₀.J
local_alias "Oc" => ct_order_l Zc w₀.carrier w₀.order
local_alias "ZEc" => preserves_zf_l Oc Zc w₀.generic
variable (a : CountablePresentation c.C w₀.order w₀.generic)

noncomputable abbrev TowerCut.extension (u : TowerCut c w₀) :=
  extension_l c.M Zc u.Q u.S u.Q (fun p => c.M.mem p u.Q ∧ w₀.J p)

/-- An arbitrary tower sequence has the identical graph, over all old
coordinates, in one genuinely generic lower tower. The smaller
forcing is strictly below δ, and depends on the sequence. No
external well-foundedness or preselected cut is needed. -/
theorem tower_cut_reads_sequence {X : c.M.Domain} {x : Ec.Domain}
    (fn : Fn0_d (a.e.map c.w) (a.e.map X) x) :
    ∃ u : TowerCut c w₀, ∃ k : FullMap c.M (u.extension c w₀),
      (∀ v, Gval_d c.M u.Q u.S u.Q (fun p => c.M.mem p u.Q ∧ w₀.J p) v (k.map v)) ∧
      ∃ y, Fn0_d (k.map c.w) (k.map X) y ∧ Fn_read_d a.e.map k.map y x := by
  have bound := tower_bounded_hits c.C c.omega c.woodin w₀.rank w₀.carrier w₀.order w₀.generic
  obtain ⟨β,W,Y,T,bδ,rW,read⟩ := bound.read c.C Oc w₀.generic a.e a.ground fn
  obtain ⟨u,bu⟩ := TowerCut.unbounded c w₀ bδ
  let ou := ct_order_l Zc u.carrier u.order
  let ZD := preserves_zf_l ou Zc u.generic
  obtain ⟨k,kg⟩ := check_map Zc ou u.generic
  obtain ⟨H,hH,_⟩ := u.generic.value_set_l Zc ou k.map kg
  have wU := ZF.v_mem_l Ic Zc rW u.rank bu
  have trace p (pW : c.M.mem p W) : (u.extension c w₀).mem (k.map p) H ↔ w₀.J p := by
    constructor
    · intro ph
      obtain ⟨q,gq,eq⟩ := (hH (k.map p)).mp ph
      exact k.inj eq ▸ gq.2
    · intro gp
      have pU := v_transitive_l Ic u.rank W wU p pW
      obtain ⟨⟨_,cond⟩,count⟩ := (w₀.carrier p).mp (w₀.generic.proper p gp).1
      have pQ := (u.carrier p).mpr ⟨⟨pU,cond⟩,count⟩
      exact (hH _).mpr ⟨p,⟨pQ,gp⟩,rfl⟩
  exact ⟨u,k,kg,transfer_table_by_graph c.C Oc w₀.generic a.e ZD k fn read trace⟩

/-- The lower extension embeds fully into the actual large extension,
commutes with the ground checks, and contains the given sequence as
an actual value. No external well-foundedness is needed. -/
theorem tower_cut_contains_sequence_checked {X : c.M.Domain} {x : Ec.Domain}
    (fn : Fn0_d (a.e.map c.w) (a.e.map X) x) :
    ∃ u : TowerCut c w₀, ∃ k : FullMap c.M (u.extension c w₀),
      (∀ v, Gval_d c.M u.Q u.S u.Q (fun p => c.M.mem p u.Q ∧ w₀.J p) v (k.map v)) ∧
      ∃ i : FullMap (u.extension c w₀) Ec,
        (∀ v, i.map (k.map v) = a.e.map v) ∧
        ∃ y, Fn0_d (k.map c.w) (k.map X) y ∧ i.map y = x := by
  obtain ⟨u,k,kg,y,fy,read⟩ := tower_cut_reads_sequence c w₀ a fn
  let ou := ct_order_l Zc u.carrier u.order
  let ZD := preserves_zf_l ou Zc u.generic
  let zf := ZEc
  obtain ⟨H,hH,_⟩ := w₀.generic.value_set_l Zc Oc a.e.map a.ground
  let Q := a.e.map u.Q
  obtainₛ T,hT := ⟪z ∈ Q | z ∈ H⟫
  have trace : ∀ z, Ec.mem z T ↔ ∃ p, (c.M.mem p u.Q ∧ w₀.J p) ∧ a.e.map p = z := by
    intro z
    constructor
    · intro hz
      obtain ⟨p,gp,rfl⟩ := (hH z).mp ((hT z).mp hz).2
      exact ⟨p,⟨a.e.mem.mp ((hT _).mp hz).1,gp⟩,rfl⟩
    · rintro ⟨p,⟨pq,gp⟩,rfl⟩
      exact (hT _).mpr ⟨a.e.mem.mpr pq,(hH _).mpr ⟨p,gp,rfl⟩⟩
  obtain ⟨k',kg',i,commute'⟩ := visible_generic_full_map Zc Oc ou w₀.generic u.generic
    a.e a.ground trace
  have eq : k'.map = k.map := funext fun v => (kg' v).unique_l ou Zc u.generic (kg v)
  have commute (v : c.M.Domain) : i.map (k.map v) = a.e.map v := by
    rw [←eq]
    exact commute' v
  refine ⟨u,k,kg,i,commute,y,fy,?_⟩
  have y' := (fe_fn_image_l ZD.1 ZEc.1 i.map i.inj i.full (k.map c.w) (k.map X) y).mp fy
  rw [commute,commute] at y'
  have image := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZD)) ZEc.1
  have jy : Fn_read_d a.e.map k.map y (i.map y) := by
    intro v z
    constructor
    · intro ent
      obtain ⟨v,_,rfl⟩ := (a.e.full _ _).mp (y'.bound_l ent).1
      obtain ⟨z,_,rfl⟩ := (a.e.full _ _).mp (y'.bound_l ent).2
      exact ⟨v,z,rfl,rfl,(image (k.map v) (k.map z) y).mpr (by rwa [commute,commute])⟩
    · rintro ⟨v,z,rfl,rfl,ent⟩
      rw [←commute v,←commute z]
      exact (image (k.map v) (k.map z) y).mp ent
  exact Fn_read_d.unique_l (ZF.modelsKP ZEc) jy read
    (fun p hp => by obtain ⟨v,_,z,_,pair⟩ := y'.1 p hp; exact ⟨v,z,pair⟩)
    (fun p hp => by obtain ⟨v,_,z,_,pair⟩ := fn.1 p hp; exact ⟨v,z,pair⟩)

theorem tower_cut_contains_sequence {X : c.M.Domain} {x : Ec.Domain}
    (fn : Fn0_d (a.e.map c.w) (a.e.map X) x) :
    ∃ u : TowerCut c w₀, ∃ k : FullMap c.M (u.extension c w₀),
      ∃ i : FullMap (u.extension c w₀) Ec,
        (∀ v, i.map (k.map v) = a.e.map v) ∧
        ∃ y, Fn0_d (k.map c.w) (k.map X) y ∧ i.map y = x := by
  obtain ⟨u,k,_,i,commute,y,fy,iy⟩ := tower_cut_contains_sequence_checked c w₀ a fn
  exact ⟨u,k,i,commute,y,fy,iy⟩

/-- The lower countable tower itself has a ground cardinal bound below
the original height, not just an external countable enumeration. -/
theorem TowerCut.ground_size_bound (u : TowerCut c w₀) :
    ∃ μ, c.M.mem μ c.δ ∧ c.M.CardinalLessOrEqual Ic u.Q μ := by
  have wd := c.woodin
  obtain ⟨ω,_,how,above,reg,strong,_,_⟩ := wd
  obtain ⟨μ,md,f,hf⟩ := ZFC.inaccessible_level_small_l Ic c.C c.omega
    (how.eq_l Zc.1 c.omega ▸ above) reg strong u.lt u.rank
  have cap : c.M.MemberSubset u.Q u.V := fun p hp => ((u.carrier p).mp hp).1.1
  obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Zc Ic cap
  exact ⟨μ,md,ZF.exists_compositionInjection Zc Ic hj hf⟩

/-- The actual small ground extension captures the visible old filter
and the prescribed tower real together, with neither an external
well-foundedness hypothesis nor a new forcing generic chosen for the
larger tower. This does not yet absorb that extension into a Lévy stage. -/
theorem tower_cut_contains_filter_and_real {Q : c.M.Domain} (qV : c.M.mem Q w₀.V)
    {H r : Ec.Domain} (hH : Ec.MemberSubset H (a.e.map Q))
    (hr : Fn0_d (a.e.map c.w) (a.e.map c.w) r) :
    ∃ u : TowerCut c w₀, (∃ μ, c.M.mem μ c.δ ∧ c.M.CardinalLessOrEqual Ic u.Q μ) ∧
      ∃ k : FullMap c.M (u.extension c w₀), ∃ i : FullMap (u.extension c w₀) Ec,
        (∀ v, i.map (k.map v) = a.e.map v) ∧ ∃ h' r', i.map h' = H ∧ i.map r' = r := by
  obtain ⟨b,p,pair,read⟩ := Levy.tower_filter_and_real_code c w₀ a qV hH hr
  have bf := rc_read_binary_l ZEc read
  obtain ⟨u,k,i,commute,b',_,image⟩ := tower_cut_contains_sequence c w₀ a bf
  let ZD := preserves_zf_l (ct_order_l Zc u.carrier u.order) Zc u.generic
  have hw := image_omega_kp_l k.map k.inj k.full Zc (ZF.modelsKP ZD) c.omega
  have rd : Rc_read_d (kp_pair_l (ZF.modelsKP ZEc)) (i.map (k.map c.w)) (i.map b') p := by
    rwa [commute,image]
  exact ⟨u,TowerCut.ground_size_bound c w₀ u,k,i,commute,Levy.joint_code_pull ZEc ZD i hw pair rd⟩


/-- A checked ground power set bounding the quotient carrier supplies
an ordinal size bound strictly below the original tower height, in
the model in which the quotient is forced. -/
theorem TowerCut.checked_subset_size_bound
    {N : Structure.{u}} (ZN : N.Models ZF) (j : FullMap c.M N)
    (u : TowerCut c w₀) {Power : c.M.Domain} {D : N.Domain}
    (power : c.M.IsPowerSetOf Power u.Q) (sub : N.MemberSubset D (j.map Power)) :
    ∃ ν, c.M.mem ν c.δ ∧ N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZN)) D (j.map ν) := by
  obtain ⟨μ,μδ,size⟩ := TowerCut.ground_size_bound c w₀ u
  obtain ⟨_,_,_,_,_,strong,_,_⟩ := c.woodin
  obtain ⟨ν,νδ,f,fi⟩ := ZF.strong_power_bound_l Ic Zc strong μδ size power
  let J := kp_pair_l (ZF.modelsKP ZN)
  have fN := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN))
    j.map j.inj j.full fi
  let P := j.map Power
  obtainₛ e, ei := ⟪D ↪ P⟫ using J via sub
  exact ⟨ν,νδ,ZF.exists_compositionInjection ZN J ei fN⟩


/-- A real captured by a small cutoff together with a visible old Lévy
stage also belongs to a genuine quotient extension of that exact old
stage. The quotient carrier lies in the checked power set of the cut
forcing, and its actual generic has a visible checked-coordinate set
in the original tower extension. -/
theorem tower_cut_real_quotient (s : Levy.InitialGeneric c.C c.w c.δ)
    (small : c.M.mem s.carrier w₀.V) {H r : Ec.Domain}
    (hit : ∀ y, Ec.mem y H ↔ ∃ p, s.filter p ∧ a.e.map p = y)
    (real : Fn0_d (a.e.map c.w) (a.e.map c.w) r) :
    let Old := extension_l c.M Zc s.carrier s.order s.carrier s.filter
    let ZOld := preserves_zf_l (Levy.poset Zc s.levy) Zc s.generic
    ∃ u : TowerCut c w₀, (∃ μ, c.M.mem μ c.δ ∧ c.M.CardinalLessOrEqual Ic u.Q μ) ∧
      ∃ i : FullMap (u.extension c w₀) Ec, (∃ v, i.map v = r) ∧
      ∃ j : FullMap c.M Old, (∀ x, Gval_d c.M s.carrier s.order s.carrier s.filter x (j.map x)) ∧
        ∃ (D T : Old.Domain) (V : Old.Domain → Prop),
          Cond_order_d Old D T D ∧ Generic_d Old D T D V ∧
          (∃ b, V b ∧ ∀ q, Old.mem q D → Entry_d Old q b T) ∧
          (∃ Power, c.M.IsPowerSetOf Power u.Q ∧ Old.MemberSubset D (j.map Power)) ∧
          (∃ Y, ∀ y, Ec.mem y Y ↔ ∃ x, V (j.map x) ∧ a.e.map x = y) ∧
          Miso_over_d (u.extension c w₀) (extension_l Old ZOld D T D V)
            (Gval_d c.M u.Q u.S u.Q (fun p => c.M.mem p u.Q ∧ w₀.J p))
            (fun x => Gval_d Old D T D V (j.map x)) := by
  have sub : Ec.MemberSubset H (a.e.map s.carrier) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (hit y).mp hy
    exact a.e.mem.mpr (s.generic.proper p hp).1
  obtain ⟨b,p,pair,rd⟩ := Levy.tower_filter_and_real_code c w₀ a small sub real
  obtain ⟨u,k,kg,i,commute,b',_,ib⟩ :=
    tower_cut_contains_sequence_checked c w₀ a (rc_read_binary_l ZEc rd)
  let ou := ct_order_l Zc u.carrier u.order
  let ZD := preserves_zf_l ou Zc u.generic
  have hw := image_omega_kp_l k.map k.inj k.full Zc (ZF.modelsKP ZD) c.omega
  have code : Rc_read_d (kp_pair_l (ZF.modelsKP ZEc)) (i.map (k.map c.w)) (i.map b') p := by
    rwa [commute,ib]
  obtain ⟨H',r',ih,ir⟩ := Levy.joint_code_pull ZEc ZD i hw pair code
  have seen : ∀ y, (u.extension c w₀).mem y H' ↔ ∃ p, s.filter p ∧ k.map p = y := by
    intro y
    constructor
    · intro hy
      have iy : Ec.mem (i.map y) H := ih ▸ i.mem.mpr hy
      obtain ⟨p,hp,ep⟩ := (hit (i.map y)).mp iy
      exact ⟨p,hp,i.inj ((commute p).trans ep)⟩
    · rintro ⟨p,hp,rfl⟩
      apply i.mem.mp
      rw [commute,ih]
      exact (hit _).mpr ⟨p,hp,rfl⟩
  let old := Levy.poset Zc s.levy
  obtain ⟨j,jg,D,T,V,order,generic,top,bound,⟨Y,vis⟩,iso⟩ :=
    visible_generic_quotient Zc ou old u.generic s.generic k kg seen
  refine ⟨u,TowerCut.ground_size_bound c w₀ u,i,⟨r',ir⟩,j,jg,D,T,V,order,generic,
    top,bound,⟨i.map Y,?_⟩,iso⟩
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := (i.full Y y).mp hy
    obtain ⟨x,hx,rfl⟩ := (vis z).mp hz
    exact ⟨x,hx,(commute x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact (i.full Y _).mpr ⟨k.map x,(vis _).mpr ⟨x,hx,rfl⟩,commute x⟩


#print axioms tower_cut_reads_sequence
#print axioms visible_generic_quotient
#print axioms visible_generic_full_map
#print axioms tower_cut_contains_sequence
#print axioms tower_cut_contains_filter_and_real
#print axioms tower_cut_real_quotient
#print axioms TowerCut.checked_subset_size_bound

end CutCapture
end UltimateL.Sealing
