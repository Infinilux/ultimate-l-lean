import UltimateL_LevyRankBound
import UltimateL_LevyOrdinaryTail
import UltimateL_LevyTowerTail
import UltimateL_LevyRealAssembly
import UltimateL_RealSideInference

/-! # A Lévy generic with every bounded piece visible in the tower

Start at height zero. Over a visible initial segment take an ordinary
disjoint tail generic inside the tower and join the two graphs. This
gives one direction of real inclusion without an absorption hypothesis.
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

def Visible (s : InitialGeneric c.C c.w c.δ) : Prop :=
  ∃ H : E.Domain, ∀ x, E.mem x H ↔ ∃ p, s.filter p ∧ a.e.map p = x

theorem Visible.seen {s : InitialGeneric c.C c.w c.δ} (v : Visible c w a s) :
    ∃ H : E.Domain, ∀ p, E.mem (a.e.map p) H ↔ s.filter p := by
  obtain ⟨H,read⟩ := v
  refine ⟨H,fun p => (read _).trans ?_⟩
  exact ⟨fun ⟨_,hp,eq⟩ => a.e.inj eq ▸ hp,fun hp => ⟨p,hp,rfl⟩⟩

theorem visible_start : ∃ s, Visible c w a s := by
  obtain ⟨z,hz,zw⟩ := c.omega.1.1
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have wδ : c.M.mem c.w c.δ := (hw.eq_l Z.1 c.omega) ▸ wd
  have zδ := reg.isLimitOrdinal.1.transitive _ wδ _ zw
  obtain ⟨K,P,U,l⟩ := levy_exists Z c.w z
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨G,g⟩ := Levy.generic Z c.omega l enum onto
  have empty (p) (hp : c.M.mem p P) : ∀ x, ¬ c.M.mem x p := by
    intro x hx
    have fn := ((l.conditions p).mp hp).1
    obtain ⟨i,y,xy⟩ := fn.1.1.1 x hx
    exact hz y (fn.1.2 i y ⟨x,xy,hx⟩).2
  let s : InitialGeneric c.C c.w c.δ := ⟨z,K,P,U,l,reg.isLimitOrdinal.1.mem zδ,zδ,G,g⟩
  refine ⟨s,a.e.map P,fun x => (a.e.full P x).trans ?_⟩
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq⟩ := g.inhabited
    exact ⟨p,g.upward q p hq hp ((l.order q p).mpr
      ⟨(g.proper _ hq).1,hp,fun y hy => (empty p hp y hy).elim⟩),rfl⟩
  · exact fun ⟨p,hp,eq⟩ => ⟨p,(g.proper _ hp).1,eq⟩

theorem Visible.extend_to {s : InitialGeneric c.C c.w c.δ} (v : Visible c w a s)
    {β : c.M.Domain} (low : c.M.mem β c.δ) (incl : c.M.MemberSubset s.height β) :
    ∃ t, Visible c w a t ∧ t.height = β ∧ InitialGeneric.Extends c.C (s := s) (t := t) := by
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have wδ : c.M.mem c.w c.δ := (hw.eq_l Z.1 c.omega) ▸ wd
  have lim := reg.isLimitOrdinal
  have small := carrier_mem_rank c.C s.levy w.rank lim s.below wδ
  obtain ⟨K,P,U,l⟩ := levy_exists Z c.w β
  have smallP := carrier_mem_rank c.C l w.rank lim low wδ
  obtain ⟨B,T,tail⟩ := ordinary_tail_exists c.C s.coord P
  have smallB := v_subset_mem_l I w.rank smallP (fun x hx => ((tail.conditions x).mp hx).1)
  obtain ⟨z,hz,_⟩ := c.omega.1.1
  have zP : c.M.mem z P := (l.conditions z).mpr
    ⟨ZF.fn_empty_l I Z c.omega hz,fun _ _ ⟨x,_,hx⟩ => (hz x hx).elim⟩
  have zB := (tail.conditions z).mpr ⟨zP,fun x hx => (hz x hx).elim⟩
  obtain ⟨H,hit⟩ := v
  obtain ⟨j,jg,A,sub,_,gen⟩ :=
    tower_bounded_tail_generic c w a s small hit smallB (tail.poset c.C) zB
  obtain ⟨t,ht,ext,seen,_⟩ := ordinary_tail_stage c.C ZE a.e s l tail
    (lim.1.mem low) low incl c.omega hit sub j jg gen
  exact ⟨t,seen,ht,ext⟩

theorem Visible.higher {s : InitialGeneric c.C c.w c.δ} (v : Visible c w a s)
    (β : c.M.Domain) (low : c.M.mem β c.δ) :
    ∃ t, Visible c w a t ∧ c.M.mem β t.height ∧ InitialGeneric.Extends c.C (s := s) (t := t) := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have both : ∃ γ, c.M.mem γ c.δ ∧ c.M.mem β γ ∧ c.M.mem s.height γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem low) s.ord with eq | lt | gt
    · obtain ⟨γ,hg,hb⟩ := lim.2.2 β low
      exact ⟨γ,hg,hb,eq ▸ hb⟩
    · obtain ⟨γ,hg,hs⟩ := lim.2.2 s.height s.below
      exact ⟨γ,hg,(lim.1.mem hg).transitive _ hs _ lt,hs⟩
    · obtain ⟨γ,hg,hb⟩ := lim.2.2 β low
      exact ⟨γ,hg,hb,(lim.1.mem hg).transitive _ hb _ gt⟩
  obtain ⟨γ,hg,hb,hs⟩ := both
  obtain ⟨t,vt,eq,ext⟩ := v.extend_to c w a hg ((lim.1.mem hg).transitive.memberSubset hs)
  exact ⟨t,vt,eq.symm ▸ hb,ext⟩

/-- The *same* filter works for every bounded cut and every checked
alphabet. In particular no extra real appears on the collapse side. -/
theorem visible_collapse :
    ∃ h : Collapse c, Keeps c.C c.δ h.H a.e ∧
      ∃ k : FullMap c.M (Collapse.extension c h),
        (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
        ∀ (X : c.M.Domain) y, Fn0_d (k.map c.w) (k.map X) y →
          ∃ x, Fn0_d (a.e.map c.w) (a.e.map X) x ∧ Fn_read_d k.map a.e.map x y := by
  obtain ⟨s,v⟩ := visible_start c w a
  obtain ⟨h,keep⟩ := collapse_of_stage_extension c w a.e (Visible c w a) s v
    (fun _ hs => hs.higher c w a) (fun _ hs => hs.seen c w a)
  let ord := Levy.poset Z h.levy
  obtain ⟨k,ck⟩ := check_map Z ord h.generic
  have bd := bounded_hits c.C c.omega h.levy c.woodin w.rank h.generic
  exact ⟨h,keep,k,ck,fun _ _ f =>
    BoundedHits.transfer_by_graph c.C ord h.generic k ck bd ZE a.e keep f⟩


/-- An actual bounded extension containing x over the checked ground. -/
def ContainsReal (s : InitialGeneric c.C c.w c.δ) (x : E.Domain) : Prop :=
  let B := extension_l c.M Z s.carrier s.order s.carrier s.filter
  ∃ (k : FullMap c.M B) (i : FullMap B E),
    (∀ y, Gval_d c.M s.carrier s.order s.carrier s.filter y (k.map y)) ∧
    (∀ y, i.map (k.map y) = a.e.map y) ∧ ∃ u, i.map u = x

theorem Visible.contains_iff_named {s : InitialGeneric c.C c.w c.δ} (v : Visible c w a s)
    {x : E.Domain} (fx : Fn0_d (a.e.map c.w) (a.e.map c.w) x) :
    ContainsReal c w a s x ↔
      ∃ τ, Fn_value_d Z a.e.map s.carrier s.order s.carrier c.w τ s.filter x := by
  let B := extension_l c.M Z s.carrier s.order s.carrier s.filter
  let ord := Levy.poset Z s.levy
  let ZB := preserves_zf_l ord Z s.generic
  constructor
  · rintro ⟨k,i,ck,align,u,rfl⟩
    exact initial_name_of_real_in_cut c.C s ZB ZE k a.e i (FullMap.identity B) align ck fx
  · rintro ⟨_,j,y,_,cj,fy,read⟩
    obtain ⟨H,hit⟩ := v
    obtain ⟨k,ck,i,align⟩ := visible_generic_full_map Z O ord w.generic s.generic a.e a.ground hit
    have same : j = k.map := funext fun z => (cj z).unique_l ord Z s.generic (ck z)
    subst j
    exact ⟨k,i,ck,align,y,read.image_eq_l (ZF.modelsKP ZE) (ZF.modelsKP ZB)
      i.map i.inj i.full a.e.full align fy (fn0_function_l (ZF.modelsKP ZE) fx).1.1⟩

/-- Only the old stage and one requested real are fixed. The target
height and the name are both supplied by the construction below. -/
def LocalCapture : Prop :=
  ∀ s, Visible c w a s → ∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
    ∃ t, Visible c w a t ∧ InitialGeneric.Extends c.C (s := s) (t := t) ∧ ContainsReal c w a t x

theorem LocalCapture.mutual_reads (capture : LocalCapture c w a) :
    ∃ h : Collapse c, ∃ k : FullMap c.M (Collapse.extension c h),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
      (∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
        ∃ y, Fn0_d (k.map c.w) (k.map c.w) y ∧ Fn_read_d a.e.map k.map y x) ∧
      (∀ y, Fn0_d (k.map c.w) (k.map c.w) y →
        ∃ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x ∧ Fn_read_d k.map a.e.map x y) := by
  obtain ⟨s₀,hs⟩ := visible_start c w a
  have step (s) (vs : Visible c w a s) (β) (hb : c.M.mem β c.δ) (x)
      (fx : Fn0_d (a.e.map c.w) (a.e.map c.w) x) :
      ∃ t, Visible c w a t ∧ c.M.mem β t.height ∧ InitialGeneric.Extends c.C (s := s) (t := t) ∧
        ∃ τ, Fn_value_d Z a.e.map t.carrier t.order t.carrier c.w τ t.filter x := by
    obtain ⟨b,vb,high,ext⟩ := vs.higher c w a β hb
    obtain ⟨t,vt,bt,hit⟩ := capture b vb x fx
    exact ⟨t,vt,bt.1 _ high,InitialGeneric.Extends.trans c.C ext bt,
      (vt.contains_iff_named c w a fx).mp hit⟩
  obtain ⟨h,k,ck,forth,back⟩ := collapse_real_match_of_absorbing_successors c w a.e
    (Visible c w a) s₀ hs step (fun _ v => v.seen c w a)
  refine ⟨h,k,ck,?_,back⟩
  intro x fx
  obtain ⟨_,y,_,fy,read⟩ := forth x fx
  exact ⟨y,fy,read⟩

/-- External well-foundedness is used only to obtain the common ambient
model. See `Levy.localCapture` for the proof of the local premise. -/
theorem LocalCapture.sameUB (wf : WellFounded c.M.mem) (capture : LocalCapture c w a) :
    ∃ h : Collapse c, SameUB c w wf h := by
  obtain ⟨h,k,ck,forth,back⟩ := capture.mutual_reads c w a
  let ZB := Collapse.zf c h
  obtain ⟨t,onto⟩ := c.count
  obtain ⟨D,ZD,e,f,_⟩ := common_outer ZE (Window.wf c w wf) (extension_countable_l Z t onto)
    ZB (Collapse.wf c wf h) (extension_countable_l Z t onto)
  have align := FullMap.unique wf ZD.1 (a.e.composed e) (k.composed f)
  obtain ⟨R,r⟩ := baire_exists_l (pairs c.C) Z c.omega
  have real := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a r
  have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZB) c.omega
  obtain ⟨S,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP ZB)) ZB hw
  have rA := (Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1 ▸ real
  have eq := baire_eq_of_mutual_reads ZE ZB ZD a.e k e f rA hs align forth back
  exact ⟨h,(sameUB_iff_sharedCuts c w wf h).mpr
    (sharedCuts_of_real_agreement c w h a k ck ZD e f real hs eq align)⟩

end UltimateL.Sealing.Levy
