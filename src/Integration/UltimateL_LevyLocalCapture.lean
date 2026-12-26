import UltimateL_RealizeAbsorption
import UltimateL_StageChain

/-! # Local capture by absorption in a single bounded ordinary tail -/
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
variable (s : Stage)
local_alias "N" => extension_l c.M Z s.carrier s.order s.carrier s.filter
local_alias "os" => Levy.poset Z s.levy
local_alias "ZN" => preserves_zf_l os Z s.generic
local_alias "CN" => preserves_zfc_l os c.C s.generic
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
variable (j : FullMap c.M N)

theorem coordinate_map {κ β K P U B S F R : c.M.Domain}
    (sk : c.M.mem s.height κ) (card : c.M.IsUncountableCardinal I c.w κ)
    (cardN : N.IsUncountableCardinal IN (j.map c.w) (j.map κ))
    (succ : c.M.SuccessorOf β κ) (high : Levy Z c.w β K P U) (tail : OrdinaryTail s.coord P B S)
    (o : Cond_order_d c.M F R F) (space : Fseq_space_d I c.w κ F)
    (order : ∀ p q, Entry_d c.M p q R ↔ c.M.mem p F ∧ c.M.mem q F ∧ c.M.MemberSubset q p) :
    ∃ b Γ, N.mem b (j.map B) ∧
      Dmap_at_d (j.map F) (j.map R) (j.map F) (j.map B) (j.map S) (j.map B) Γ b := by
  have kb := (succ κ).mpr (.inr (fun _ => Iff.rfl))
  have ob := KP.successor_isOrdinal (ZF.modelsKP Z) card.1.1 succ
  have outside (n x) (h : KPair_d c.M x κ n) : ¬ c.M.mem x s.coord := by
    intro hx
    obtain ⟨α,ha,z,_,pair⟩ := (s.levy.positions x).mp hx
    obtain ⟨rfl,_⟩ := kpair_injective_l c.M h pair
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (card.1.1.transitive _ sk _ ha)
  obtain ⟨_,size⟩ := tail_size c.C c.omega card succ high tail
  have f := image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN))
    j.map j.inj j.full size
  have hw := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) c.omega
  obtain ⟨enum,onto⟩ := c.count
  exact tail_map c.C c.omega high tail kb outside ob card.2 CN j
    (extension_countable_l Z enum onto) cardN ⟨_,f⟩
    (image_fseq_l Z ZN j.map j.inj j.full c.omega hw space)
    (image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full o)
    (image_subset_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full order)

theorem localCapture : LocalCapture c w a := by
  intro b vs x fx
  obtain ⟨H,hit⟩ := id vs
  obtain ⟨u,k,ck,i,align,⟨v,rfl⟩,Y,seen⟩ := visible_cut c w a b hit fx
  let N₀ := extension_l c.M Z b.carrier b.order b.carrier b.filter
  let old := Levy.poset Z b.levy
  let zn := preserves_zf_l old Z b.generic
  let cn := preserves_zfc_l old c.C b.generic
  let cut := ct_order_l Z u.carrier u.order
  let za := preserves_zf_l cut Z u.generic
  obtain ⟨l,cl,D,T,V,ord,gen,⟨d,hd,top⟩,⟨_,pow,sub⟩,_,iso⟩ :=
    visible_generic_quotient Z cut old u.generic b.generic k ck seen
  have square : Miso_over_d (u.extension c w) (extension_l N₀ zn D T D V)
      (fun z y => k.map z = y) (fun z => Gval_d N₀ D T D V (l.map z)) := by
    obtain ⟨f,mem,inj,onto,over⟩ := iso
    refine ⟨f,mem,inj,onto,fun z y => Iff.trans ?_ (over z y)⟩
    exact ⟨fun eq => eq ▸ ck z,fun h => (ck z).unique_l cut Z u.generic h⟩
  obtain ⟨κ,bk,kδ,card,cardN,small⟩ := high_coordinate c w b l cl u pow sub
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  obtain ⟨β,succ⟩ := KP.exists_successor (ZF.modelsKP Z) κ
  have bd := YesMetaZFC.SetTheory.Pmax.Prep.succ_mem_limit_l Z lim kδ succ
  have kb := (succ κ).mpr (.inr (fun _ => Iff.rfl))
  have ob := lim.1.mem bd
  have incl := ob.transitive.memberSubset (ob.transitive _ kb _ bk)
  obtain ⟨K,P,U,high⟩ := levy_exists Z c.w β
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists c.C b.coord P
  obtain ⟨F,R,space,o,order⟩ := fseq_collapse_order_l Z c.omega κ
  obtain ⟨q,Γ,hq,map⟩ := coordinate_map c b l bk card cardN succ high tail o space order
  have fs := ZF.v_fseq_mem_l I Z w.rank lim c.omega
    (ZF.v_ordinal_mem_l I Z w.rank (lim.1.transitive _ kδ _ card.2))
    (ZF.v_ordinal_mem_l I Z w.rank kδ) space
  obtain ⟨z,_,hz⟩ := c.omega.1.1
  obtain ⟨p,fp,_⟩ := fn0_constant_l (ZF.modelsKP Z) (A := z) card.2
  have hp := (space p).mpr ⟨z,hz,fn0_function_l (ZF.modelsKP Z) fp⟩
  obtain ⟨L,big,e,fix⟩ := cut_extension c w a u k ck o fs hp
  have oldTail := image_cond_order_l (ZF.modelsKP Z) zn.1 l.map l.inj l.full (tail.poset c.C)
  obtain ⟨W,g,comp⟩ := absorb_quotient c.C cn za l k ord gen top hd square o space order
    c.omega cardN small big oldTail hq map
  have orderA := image_cond_order_l (ZF.modelsKP Z) za.1 k.map k.inj k.full o
  have zy := preserves_zf_l orderA za big
  obtain ⟨m,cm⟩ := check_map za orderA big
  refine realize_stage c w a b l cl high tail ob bd incl vs za zy k i align m e
    (fun z => fix z _ (cm _)) g ?_ fx
  obtain ⟨f,mem,inj,onto,over⟩ := comp
  refine ⟨f,mem,inj,onto,fun z y => Iff.trans ?_ (over z y)⟩
  exact ⟨fun eq => eq ▸ cm _,fun h => (cm _).unique_l orderA za big h⟩

end UltimateL.Sealing.Levy
