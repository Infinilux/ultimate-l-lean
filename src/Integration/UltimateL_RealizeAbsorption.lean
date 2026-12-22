import UltimateL_TailWindow

/-! # Realize the absorbed quotient as an extension of the original filter -/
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
variable (j : FullMap c.M N) (cj : ∀ x, Gval_d c.M s.carrier s.order s.carrier s.filter x (j.map x))

include cj in
/-- The two maps from the cut to the tower may differ on new objects.
A stage name for the chosen real only uses their agreement on ground
coordinates. The old filter is preserved as a literal restriction. -/
theorem realize_stage {β K P U B S : c.M.Domain}
    (high : Levy Z c.w β K P U) (tail : OrdinaryTail s.coord P B S)
    (ob : c.M.IsOrdinal β) (bd : c.M.mem β c.δ) (incl : c.M.MemberSubset s.height β)
    (vs : Visible c w a s)
    {A Y : Structure.{u}} (za : A.Models ZF) (zy : Y.Models ZF)
    (k : FullMap c.M A) (i : FullMap A E) (align : ∀ x, i.map (k.map x) = a.e.map x)
    (m : FullMap A Y) (e : FullMap Y E) (fixed : ∀ x, e.map (m.map (k.map x)) = a.e.map x)
    {W : N.Domain → Prop} (g : Generic_d N (j.map B) (j.map S) (j.map B) W)
    (iso : Miso_over_d Y (extension_l N ZN (j.map B) (j.map S) (j.map B) W)
      (fun x y => m.map (k.map x) = y)
      (fun x => Gval_d N (j.map B) (j.map S) (j.map B) W (j.map x)))
    {v : A.Domain} (real : Fn0_d (a.e.map c.w) (a.e.map c.w) (i.map v)) :
    ∃ t, Visible c w a t ∧ InitialGeneric.Extends c.C (s := s) (t := t) ∧
      ContainsReal c w a t (i.map v) := by
  have ord := image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full (tail.poset c.C)
  obtain ⟨l,linj,_,base,_,_,H,hit,_⟩ := iso.realize_l ZN ord g zy.1 (j := j.map)
  have commute (x) : e.map (l (j.map x)) = a.e.map x :=
    (congrArg e.map ((base x _).mp rfl)).trans (fixed x)
  have tr (p) : E.mem (a.e.map p) (e.map H) ↔ W (j.map p) := by
    rw [←commute,e.mem,hit]
    constructor
    · rintro ⟨q,hq,eq⟩
      exact linj eq ▸ hq
    · exact fun h => ⟨_,h,rfl⟩
  have sub : E.MemberSubset (e.map H) (a.e.map B) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (e.full _ _).mp hx
    obtain ⟨q,hq,rfl⟩ := (hit y).mp hy
    obtain ⟨p,hp,rfl⟩ := (j.full _ _).mp (g.proper _ hq).1
    rw [commute]
    exact a.e.mem.mpr hp
  have eq : Em_generic_d j.map (fun p => E.mem (a.e.map p) (e.map H)) = W := by
    funext q
    apply propext
    constructor
    · exact fun ⟨p,hp,eq⟩ => eq ▸ (tr p).mp hp
    · intro hq
      obtain ⟨p,_,rfl⟩ := (j.full _ _).mp (g.proper _ hq).1
      exact ⟨p,(tr _).mpr hq,rfl⟩
  obtain ⟨old,seen⟩ := vs
  have stage := ordinary_tail_stage c.C ZE a.e s high tail ob bd incl c.omega seen sub j cj
    (eq.symm ▸ g)
  rw [eq] at stage
  obtain ⟨t,_,ext,vt,comp⟩ := stage
  obtain ⟨f,mem,inj,onto,over⟩ := iso.trans_l comp.symm_l
  let d := FullMap.mk f inj (fun x y => ⟨fun hy => by
    obtain ⟨z,hz⟩ := onto y
    exact ⟨z,(mem _ _).mpr (hz.symm ▸ hy),hz⟩,
    fun ⟨z,hz,eq⟩ => eq ▸ (mem _ _).mp hz⟩)
  have vt' : Visible c w a t := vt
  exact ⟨t,vt',ext,(vt'.contains_iff_named c w a real).mpr
    (initial_name_of_real_in_cut c.C t za ZE k a.e i (m.composed d) align
      (fun x => (over x _).mp rfl) real)⟩

end UltimateL.Sealing.Levy
