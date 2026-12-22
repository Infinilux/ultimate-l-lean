import UltimateL_TailSurjection
import YesMetaZFC.Model.Forcing.Ground.SubsetOrder
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.Model.Forcing.Collapse.NameCode

/-! # From a finite sequence collapse to an ordinary tail over a visible stage -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ β K P U K₀ B S : M.Domain}

section Push
variable (zM : M.Models ZF) {Q R Γ b : M.Domain} (o : Cond_order_d M Q R Q)
    (l : Cond_order_d M B S B) (h : Dmap_at_d Q R Q B S B Γ b) (hb : M.mem b B)
    {G : M.Domain → Prop} (g : Generic_d M Q R Q G)

include o l h hb g in
/-- Only a cone of the target needs to be in the dense comparison. -/
theorem push_cone :
    Generic_d M B S B (Push_generic_d B S Γ G) ∧
    Miso_over_d (extension_l M zM Q R Q G) (extension_l M zM B S B (Push_generic_d B S Γ G))
      (Gval_d M Q R Q G) (Gval_d M B S B (Push_generic_d B S Γ G)) := by
  have target := h.push_generic_l zM l hb g
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨x,px⟩ := h.total p (g.proper p hp).1 (g.proper p hp).2
  have gb : Push_generic_d B S Γ G b := ⟨hb,p,x,hp,px,(h.range p x px).2.2⟩
  have iso := h.toReg_map_d.dense_ground_l zM o l h.functional target gb h.dense
  have eq : Pull_generic_d M Γ (Push_generic_d B S Γ G) = G := by
    funext q
    apply propext
    constructor
    · rintro ⟨y,qy,hy,t,v,gt,tv,vy⟩
      apply (g.mem_iff_compatible_l zM o (h.domain _ _ qy).1).mpr
      intro r gr
      obtain ⟨s,gs,sr,st⟩ := g.directed r t gr gt
      obtain ⟨m,sm⟩ := h.total s (g.proper _ gs).1 (g.proper _ gs).2
      obtain ⟨n,rn⟩ := h.total r (g.proper _ gr).1 (g.proper _ gr).2
      have hm := (h.domain s m sm).2.2
      exact h.compat r q n y rn qy ⟨m,⟨hm.1,hm.2,h.mono _ _ _ _ sm rn sr⟩,
        l.trans m v y hm.1 (h.domain _ _ tv).2.2.1 hy (h.mono _ _ _ _ sm tv st) vy⟩
    · intro gq
      obtain ⟨y,qy⟩ := h.total q (g.proper _ gq).1 (g.proper _ gq).2
      have hy := (h.domain _ _ qy).2.2.1
      exact ⟨y,qy,hy,q,y,gq,qy,l.refl _ hy⟩
  rw [eq] at iso
  exact ⟨target,iso⟩
end Push

theorem tail_map (hw : M.IsOmega ω) (high : Levy Z ω β K P U) (tail : OrdinaryTail K₀ P B S)
    (kb : M.mem κ β) (outside : ∀ n x, KPair_d M x κ n → ¬ M.mem x K₀)
    (ob : M.IsOrdinal β) (wk : M.mem ω κ) {N : Structure.{u}} (CN : N.Models ZFC)
    (i : FullMap M N) (cnt : ∃ enum : Nat → N.Domain, Function.Surjective enum)
    (card : N.IsUncountableCardinal (pairs CN) (i.map ω) (i.map κ))
    (size : N.CardinalLessOrEqual (pairs CN) (i.map B) (i.map κ))
    {F R : N.Domain} (space : Fseq_space_d (pairs CN) (i.map ω) (i.map κ) F)
    (o : Cond_order_d N F R F)
    (order : ∀ p q, Entry_d N p q R ↔ N.mem p F ∧ N.mem q F ∧ N.MemberSubset q p) :
    ∃ b Γ, N.mem b (i.map B) ∧ Dmap_at_d F R F (i.map B) (i.map S) (i.map B) Γ b := by
  let ZN := ZFC.models_zf_l CN
  obtain ⟨b,empty,_⟩ := hw.1.1
  have bp : M.mem b P := (high.conditions _).mpr
    ⟨ZF.fn_empty_l I Z hw empty,fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩
  have hb := i.mem.mpr ((tail.conditions _).mpr ⟨bp,fun x hx => (empty x hx).elim⟩)
  have L := image_cond_order_l (ZF.modelsKP Z) ZN.1 i.map i.inj i.full (tail.poset C)
  obtain ⟨enum,onto⟩ := cnt
  obtain ⟨G,g,gb⟩ := internal_generic_l L enum onto hb
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP ZN) _ (eq ▸ hb))
  have top (q) (hq : N.mem q (i.map B)) : Entry_d N q (i.map b) (i.map S) := by
    obtain ⟨r,hr,rfl⟩ := (i.full _ _).mp hq
    exact (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp
      ((tail.order _ _).mpr ⟨hr,i.mem.mp hb,fun _ h => (empty _ h).elim⟩)
  obtain ⟨j,ck⟩ := check_map ZN L g
  obtain ⟨_,fn,surj⟩ := coordinate_surjection C hw high tail kb outside ob wk ZN i g j ck
  obtain ⟨p,hp,coll⟩ := collapse_at_condition ZN L g gb top j ck fn surj
  have wN := image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP ZN) hw
  obtain ⟨Γ,map,_,_⟩ := kripke_generic_l CN L wN card size space o order g hp coll
  exact ⟨p,Γ,(g.proper _ hp).1,map⟩


section Comparison
variable {N A : Structure.{u}} (CN : N.Models ZFC) (ZA : A.Models ZF)
local_alias "ZN" => ZFC.models_zf_l CN
variable (j : FullMap M N) (k : FullMap M A)
    {D T d : N.Domain} {V : N.Domain → Prop} (ord : Cond_order_d N D T D)
    (gen : Generic_d N D T D V)
    (top : ∀ q, N.mem q D → Entry_d N q d T) (hd : V d)
local_alias "X" => extension_l N ZN D T D V
local_alias "ZX" => preserves_zf_l ord ZN gen
variable (iso : Miso_over_d A X (fun x y => k.map x = y) (fun x => Gval_d N D T D V (j.map x)))
    {F R : M.Domain} (o : Cond_order_d M F R F)
    (space : Fseq_space_d I ω κ F)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)
    (hw : M.IsOmega ω)
    (card : N.IsUncountableCardinal (pairs CN) (j.map ω) (j.map κ))
    (small : N.CardinalLessOrEqual (pairs CN) D (j.map κ))
    {H : M.Domain → Prop}
    (big : Generic_d A (k.map F) (k.map R) (k.map F) (Em_generic_d k.map H))
local_alias "Y" => extension_l A ZA (k.map F) (k.map R) (k.map F) (Em_generic_d k.map H)

include ord gen top hd iso o space order hw card small big in
/-- Absorb the given quotient generic and push down the chosen cone.
The comparison fixes each ground parameter and keeps the actual second
extension, so it retains any prescribed real from the intermediate cut. -/
theorem absorb_quotient {B S b Γ : N.Domain}
    (l : Cond_order_d N B S B) (hb : N.mem b B)
    (map : Dmap_at_d (j.map F) (j.map R) (j.map F) B S B Γ b) :
    ∃ W, Generic_d N B S B W ∧
      Miso_over_d Y (extension_l N ZN B S B W)
        (fun x => Gval_d A (k.map F) (k.map R) (k.map F) (Em_generic_d k.map H) (k.map x))
        (fun x => Gval_d N B S B W (j.map x)) := by
  obtain ⟨e,checks,full,inj⟩ := check_map_l ord ZN gen hd
  have square : Miso_over_d A X (fun x y => k.map x = y) (fun x y => e (j.map x) = y) := by
    obtain ⟨f,mem,fi,onto,over⟩ := iso
    exact ⟨f,mem,fi,onto,fun x y => (over x y).trans
      (gval_check_map_l ord ZN gen hd e checks _ _)⟩
  have oA := image_cond_order_l (ZF.modelsKP Z) ZA.1 k.map k.inj k.full o
  obtain ⟨lifted,cmp⟩ := square.iterate_l ZA ZX (j := k.map) (k := e ∘ j.map) oA big
  have oN := image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full o
  have oX := image_cond_order_l (ZF.modelsKP ZN) ZX.1 e inj full oN
  have hwN := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) hw
  have spaceN := image_fseq_l Z ZN j.map j.inj j.full hw hwN space
  have orderN := image_subset_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full order
  obtain ⟨G,g,absorb⟩ := fseq_pair_absorption_l CN ord oN hwN card small spaceN orderN top
    gen hd e checks (fun _ _ _ _ => Iff.rfl) oX lifted
  obtain ⟨push,transport⟩ := push_cone ZN oN l map hb g
  exact ⟨_,push,cmp.trans_l ((absorb.symm_l.trans_l transport).comp_l j.map)⟩
end Comparison

end UltimateL.Sealing.Levy
