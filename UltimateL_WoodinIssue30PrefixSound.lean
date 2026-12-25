import UltimateL_WoodinIssue30CaptureFront
/-! # Every real on any admitted prefix comes from the original K. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


open UltimateL.Sealing

theorem Table.splice (z : N.Models ZF) (e : FullMap N M)
    {G : N.Domain → Prop} {A P Q : N.Domain} {H x : M.Domain}
    (sub : M.MemberSubset H (e.map P))
    (gp : ∀ c, G c → N.mem c Q)
    (front : Table e P G H)
    (read : Table e A (fun p => M.mem (e.map p) H) x) :
    Table e A G x := by
  obtain ⟨T,tab⟩ := front
  obtain ⟨F,law⟩ := read
  let i := kp_pair_l (ZF.modelsKP z)
  obtainₛ B,prod := ⟪A × Q⟫ using i
  obtainₛ U,sep := ⟪t ∈ B | ∃ d ∈ A, ∃ c ∈ Q, kpair0_sat_l(t,d,c) ∧
    ∃ p ∈ P, Rd_entry_d(d,p,F) ∧ Rd_entry_d(p,c,T)⟫
  have relation (d c : N.Domain) : Rd_entry_d (M:=N) d c U ↔ N.mem d A ∧ N.mem c Q ∧
      ∃ p, N.mem p P ∧ Rd_entry_d (M:=N) d p F ∧ Rd_entry_d (M:=N) p c T := by
    constructor
    · rintro ⟨t,pair,ht⟩
      obtain ⟨_,d',hd,c',hc,pair',h⟩ := (sep t).mp ht
      obtain ⟨rfl,rfl⟩ := i.injective pair pair'
      exact ⟨hd,hc,h⟩
    · rintro ⟨hd,hc,h⟩
      obtain ⟨t,pair⟩ := i.total d c
      exact ⟨t,pair,(sep t).mpr ⟨(prod t).mpr ⟨d,hd,c,hc,pair⟩,d,hd,c,hc,pair,h⟩⟩
  refine ⟨U,?_⟩
  intro d hd
  apply (law d hd).trans
  constructor
  · rintro ⟨p,hp,dp⟩
    have pp := e.mem.mp (sub _ hp)
    obtain ⟨c,hc,pc⟩ := (tab p pp).mp hp
    exact ⟨c,hc,(relation d c).mpr ⟨hd,gp _ hc,p,pp,dp,pc⟩⟩
  · rintro ⟨c,hc,dc⟩
    obtain ⟨_,_,p,pp,dp,pc⟩ := (relation d c).mp dc
    exact ⟨p,(tab p pp).mpr ⟨c,hc,pc⟩,dp⟩

end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


theorem sound (hw : M.IsOmega w) (q : OnStages Φ)
    {α P : D.left.Domain} {H x : M.Domain} (h : s.Front α P H)
    (read : ReadsReal D s.native H x) : s.ByTable x := by
  obtain ⟨old,u,tab⟩ := h
  obtain ⟨A,prod,rep⟩ := read
  obtain ⟨t,at',ut⟩ := s.above_two old.1 u.below
  obtain ⟨b,tb⟩ := s.later t
  let e := s.levelMap hw q b
  let i := s.ambient hw q b
  let z := ZFC.models_zf_l (s.level_zfc hw q b)
  let n := s.levelOmega hw q b
  obtain ⟨_,_,P',_,_,rfl,_,_⟩ := s.open_prefix hw q b t tb old at'
  obtainₛ J,sq := ⟪n × n⟫ using (kp_pair_l (ZF.modelsKP z))
  have full := image_product_l (hEN:=s.native.1) (hPN:=KP.exists_pair s.native) e.map e.inj e.full sq
  have eq := product_unique s.native prod full
  subst A
  let Q := s.localTower hw q b t tb
  have cut (B) := Table.restrict (e:=D.groundMap) (i:=i)
    (s.level_zfc hw q b) s.native (s.level_rich hw q b) (fun _ => rfl)
    (G:=s.lowFilter t) B Q (fun _ h => h.2)
  have read' := Table.restrict (e:=D.groundMap) (i:=i)
    (s.level_zfc hw q b) s.native (s.level_rich hw q b) (fun _ => rfl)
    (G:=fun p => M.mem p.val H) J P' (fun _ h => old.2.1 _ h) x
  have first := (cut P' H).mp (s.raise_table q u t ut tab)
  exact ⟨t,e.map J,full,(cut J x).mpr (Table.splice z i (P:=P') (Q:=Q) old.2.1
    (fun _ h => h.2) first (read'.mp rep))⟩

end SmallFactor
#print axioms SmallFactor.sound
end UltimateL.Intro.WeakCollapse.Steel66
