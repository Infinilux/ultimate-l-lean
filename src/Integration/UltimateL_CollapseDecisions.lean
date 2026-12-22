import UltimateL_CollapseQuery

/-! # The two forcing decisions for a selected set

A bounded name and the condition deciding the query can be at different
heights. Both filters must be visible in the *same* tower extension.
No external well-foundedness or standardness of omega is required. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy

def polarity : Bool → Prop → Prop
  | true, P => P
  | false, P => ¬ P

noncomputable def signedQuery : Bool → Formula 1 5
  | true => query
  | false => .neg query

theorem signed_closed (d) : (signedQuery d).FreeClosed := by
  cases d <;> exact query_closed

section Forcing
variable {M : Structure.{u}} (Z : M.Models ZF) {P U o Y F T τ b : M.Domain}
    (ord : Cond_order_d M P U P) {H : M.Domain → Prop} (gen : Generic_d M P U P H)
local_alias "D" => extension_l M Z P U P H

def Decision (d : Bool) (P U o Y F T τ b p : M.Domain) : Prop :=
  ∃ t₀ t₁ t₂ t₃, Check_d M b o t₀ ∧ Check_d M b Y t₁ ∧
    Check_d M b F t₂ ∧ Check_d M b T t₃ ∧
    Forces_d M P U P (signedQuery d) ⟨fun n => [t₀,t₁,t₂,t₃,τ].get n,fun _ => b⟩ p

include ord gen in
theorem forcing_decision (k : FullMap M D) (ck : ∀ t, Gval_d M P U P H t (k.map t))
    (hb : H b) {z : D.Domain} (val : Qval_d M P U P H τ z) (d : Bool) :
    (∃ p, H p ∧ Decision (M := M) d P U o Y F T τ b p) ↔
      polarity d (Formula.satisfies
        (⟨fun n => [k.map o,k.map Y,k.map F,k.map T,z].get n,fun _ => z⟩ : Env D 5) query) := by
  let η : Env D 5 := ⟨fun n => [k.map o,k.map Y,k.map F,k.map T,z].get n,fun _ => z⟩
  have h := (gen.proper _ hb).1
  have read (x t) (c : Check_d M b x t) : Qval_d M P U P H t (k.map x) := by
    obtain ⟨y,v⟩ := name_value_l (R := U) (z := P) (U := H)
      (check_name_l M (check_range_l M Z) h c)
    exact ((ck x).unique_l ord Z gen ⟨b,t,hb,c,v⟩).symm ▸ v
  have eq : Formula.satisfies η (signedQuery d) ↔ polarity d (Formula.satisfies η query) := by
    cases d
    · exact Formula.satisfies_neg_iff η _
    · exact Iff.rfl
  refine Iff.trans ?_ eq
  have truth {t₀ t₁ t₂ t₃} (c₀ : Check_d M b o t₀) (c₁ : Check_d M b Y t₁)
      (c₂ : Check_d M b F t₂) (c₃ : Check_d M b T t₃) :=
    forcing_closed_truth_l Z ord gen (signedQuery d) (signed_closed d)
      ⟨fun n => [t₀,t₁,t₂,t₃,τ].get n,fun _ => b⟩ η
      (Fin.cases (read _ _ c₀) (Fin.cases (read _ _ c₁) (Fin.cases (read _ _ c₂)
        (Fin.cases (read _ _ c₃) (Fin.cases val (fun i => i.elim0))))))
  constructor
  · rintro ⟨p,hp,_,_,_,_,c₀,c₁,c₂,c₃,force⟩
    exact (truth c₀ c₁ c₂ c₃).mp ⟨p,hp,force⟩
  · intro yes
    obtain ⟨t₀,h₀,_⟩ := zf_check_l M Z h o
    obtain ⟨t₁,h₁,_⟩ := zf_check_l M Z h Y
    obtain ⟨t₂,h₂,_⟩ := zf_check_l M Z h F
    obtain ⟨t₃,h₃,_⟩ := zf_check_l M Z h T
    obtain ⟨p,hp,force⟩ := (truth h₀ h₁ h₂ h₃).mpr yes
    exact ⟨p,hp,t₀,t₁,t₂,t₃,h₀,h₁,h₂,h₃,force⟩

end Forcing

variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

local_alias "Stage" => InitialGeneric c.C c.w c.δ
local_alias "i" => a.i.map
local_alias "j" => a.j
local_alias "e" => a.e.map
variable {R Γ B A σ H Y F T S K P U : c.M.Domain}
    (pair : GroundPair Z c.w R B H Y F T S)
    (cover : Cr_force_cover_d (M := c.M) w.P w.U c.w Y F T S)
    (good : TopGamma (M := c.M) c.w R Γ)
    (pick : Marked (M := c.M) R Γ B A σ)
    (high : Levy Z c.w c.δ K P U)
    {s : Stage} {x : E.Domain} {τ b : c.M.Domain}
    (fx : Fn0_d (e c.w) (e c.w) x)
    (named : Fn_value_d Z e s.carrier s.order s.carrier c.w τ s.filter x)
    (hb : s.filter b)

include pair cover good pick high fx named hb in
theorem decisions_on_chain (d : Bool) (t : Stage) (vt : Visible c w a t)
    (st : InitialGeneric.Extends c.C (s := s) (t := t)) :
    ∃ G : c.M.Domain → Prop, (∀ p, t.filter p → G p) ∧
      (∀ p, G p → ∃ u, Visible c w a u ∧ InitialGeneric.Extends c.C (s := t) (t := u) ∧
        u.filter p) ∧
      (polarity d (E.mem x (i (j A))) ↔
        ∃ p, G p ∧ Decision (M := c.M) d P U c.w Y F T τ b p) := by
  obtain ⟨G,g,through,seen,k,ck,kept,D,ZD,f,l,align,read⟩ :=
    aligned_visible_collapse_from c w a t vt high
  let h : Collapse c := ⟨K,P,U,high,G,g⟩
  let L := Collapse.zf c h
  have od := v_ordinal_l I w.rank
  have restr (p) (hp : c.M.mem p s.carrier) : s.filter p ↔ G p :=
    (st.2 p hp).trans (through p (initial_carrier c.C s.levy t.levy st.1 p hp))
  have gb := (restr b (s.generic.proper _ hb).1).mp hb
  refine ⟨G,fun p hp => (through p (t.generic.proper p hp).1).mp hp,seen,?_⟩
  let o := Levy.poset Z high
  obtain ⟨k',y,q,ck',fy,ry⟩ := initial_name_persists c.C s high c.omega
    (od.transitive _ s.below) g restr named
  obtain rfl : k' = k.map := funext fun z => (ck' z).unique_l o Z g (ck z)
  obtain ⟨re,ge⟩ := countable_sealing c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
    (countable_maximality_for_trace c w a) pair.1 good (countableTowerSteel c w a R Γ pair.1 good)
  have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP L) c.omega
  obtain ⟨r,hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP L)) L hw
  obtain ⟨u,hu⟩ := topGamma_exists L (k.map c.w) r
  have bound := bounded_hits c.C c.omega high c.woodin w.rank g
  have re' := (Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1 ▸ re
  have rr := baire_eq_of_mutual_reads ZE L ZD a.e k f l re' hr align
    (read (localCapture c w a)) (fun _ ff =>
      BoundedHits.transfer_by_graph c.C o g k ck bound ZE a.e kept ff)
  let side : RealCollapseSide c w a (i (j R)) := ⟨h,D,ZD,f,l,k,ck,align,r,hr,rr⟩
  let m : Match c w a.e (i (j R)) (i (j Γ)) :=
    ⟨h,D,ZD,f,l,k,ck,fun z _ => align z,k.map c.w,r,u,hr,hu,rr,side.collections c w a re ge hu⟩
  have same : f.map x = l.map y := by
    have funx := fn0_function_l (ZF.modelsKP ZE) fx
    have im := image_function_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
      f.map f.inj f.full funx
    have bg := ry.background_image_l f.map f.full funx.1.1
    exact (bg.image_eq_l (ZF.modelsKP ZD) (ZF.modelsKP L) l.map l.inj l.full
      (a.e.composed f).full (fun z => (align z).symm) fy im.1.1).symm
  have eq := matched_query c w a pair cover pick m (x := x) (z := y) same
  refine Iff.trans ?_ (forcing_decision Z o g k ck gb q d).symm
  exact congrArg (polarity d) (propext eq) |>.to_iff

include pair cover good pick high fx named hb in
theorem visible_decision (vs : Visible c w a s) (d : Bool) :
    polarity d (E.mem x (i (j A))) ↔
      ∃ t, Visible c w a t ∧ InitialGeneric.Extends c.C (s := s) (t := t) ∧
        ∃ p, t.filter p ∧ Decision (M := c.M) d P U c.w Y F T τ b p := by
  constructor
  · intro h
    obtain ⟨_,_,seen,eq⟩ := decisions_on_chain c w a pair cover good pick high fx named hb d s vs
      ⟨fun _ mem => mem,fun _ _ => Iff.rfl⟩
    obtain ⟨p,hp,f⟩ := eq.mp h
    obtain ⟨t,vt,st,pt⟩ := seen p hp
    exact ⟨t,vt,st,p,pt,f⟩
  · rintro ⟨t,vt,st,p,hp,f⟩
    obtain ⟨_,through,_,eq⟩ := decisions_on_chain c w a pair cover good pick high fx named hb d t vt st
    exact eq.mpr ⟨p,through p hp,f⟩

end UltimateL.Intro.WeakCollapse
