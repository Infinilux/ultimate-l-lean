import UltimateL_LevyRankBound
import UltimateL_CutExtension
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax

/-! # Choosing one bounded coordinate above the old collapse and quotient -/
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

theorem stage_small : c.M.mem s.carrier w.V := by
  obtain ⟨_,_,hω,above,reg,_,_,_⟩ := c.woodin
  exact carrier_mem_rank c.C s.levy w.rank reg.isLimitOrdinal s.below
    (hω.eq_l Z.1 c.omega ▸ above)

private theorem upper {α β : c.M.Domain} (ha : c.M.mem α c.δ) (hb : c.M.mem β c.δ) :
    ∃ γ, c.M.mem γ c.δ ∧ c.M.mem α γ ∧ c.M.mem β γ := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem ha) (lim.1.mem hb) with eq | lt | gt
  · obtain ⟨γ,hg,h⟩ := lim.2.2 α ha
    exact ⟨γ,hg,h,eq ▸ h⟩
  · obtain ⟨γ,hg,h⟩ := lim.2.2 β hb
    exact ⟨γ,hg,(lim.1.mem hg).transitive _ h _ lt,h⟩
  · obtain ⟨γ,hg,h⟩ := lim.2.2 α ha
    exact ⟨γ,hg,h,(lim.1.mem hg).transitive _ h _ gt⟩

include cj in
theorem high_coordinate (u₀ : TowerCut c w) {D : N.Domain} {Power : c.M.Domain}
    (pow : c.M.IsPowerSetOf Power u₀.Q) (sub : N.MemberSubset D (j.map Power)) :
    ∃ κ, c.M.mem s.height κ ∧ c.M.mem κ c.δ ∧ c.M.IsUncountableCardinal I c.w κ ∧
      N.IsUncountableCardinal IN (j.map c.w) (j.map κ) ∧ N.CardinalLessOrEqual IN D (j.map κ) := by
  obtain ⟨ν,nδ,dsize⟩ := TowerCut.checked_subset_size_bound c w ZN j u₀ pow sub
  obtain ⟨_,_,hw,above,reg,strong,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  obtain ⟨ξ,V,xd,rank,sv⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 _).mp (stage_small c w s)
  obtain ⟨μ,md,_,vi⟩ := ZFC.inaccessible_level_small_l I c.C c.omega
    (hw.eq_l Z.1 c.omega ▸ above) reg strong xd rank
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rank _ sv)
  have bound := ZF.exists_compositionInjection Z I inc vi
  obtain ⟨b,bd,mb,nb⟩ := upper c md nδ
  obtain ⟨d,dd,bd',sd⟩ := upper c bd s.below
  obtain ⟨κ,dk,kd,wk,rk,_⟩ := woodin_inaccessible_above_l I c.C c.omega c.woodin dd
  have tr := rk.isCardinal.1.transitive
  have bk := tr _ dk _ bd'
  have nk := tr _ bk _ nb
  obtain ⟨b₀,gb⟩ := s.generic.inhabited
  have checks (x t) (h : Check_d c.M b₀ x t) :
      Qval_d c.M s.carrier s.order s.carrier s.filter t (j.map x) := by
    obtain ⟨y,hy⟩ := name_value_l (R := s.order) (z := s.carrier) (U := s.filter)
      (check_name_l c.M (check_range_l c.M Z) (s.generic.proper _ gb).1 h)
    exact ((cj x).unique_l os Z s.generic ⟨b₀,t,gb,h,hy⟩).symm ▸ hy
  have card := small_cardinal_l os c.C s.generic c.omega wk (tr _ bk _ mb) bound gb
    j.map j.inj j.full checks rk.isCardinal
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection ZN IN (card.1.transitive.memberSubset (j.mem.mpr nk))
  obtain ⟨_,f⟩ := dsize
  exact ⟨κ,tr _ dk _ sd,kd,⟨rk.isCardinal,wk⟩,⟨card,j.mem.mpr wk⟩,
    ZF.exists_compositionInjection ZN IN f incl⟩

theorem visible_cut {H r : E.Domain}
    (hit : ∀ y, E.mem y H ↔ ∃ p, s.filter p ∧ a.e.map p = y)
    (real : Fn0_d (a.e.map c.w) (a.e.map c.w) r) :
    ∃ u₀ : TowerCut c w, ∃ k : FullMap c.M (u₀.extension c w),
      (∀ x, Gval_d c.M u₀.Q u₀.S u₀.Q (fun p => c.M.mem p u₀.Q ∧ w.J p) x (k.map x)) ∧
      ∃ i : FullMap (u₀.extension c w) E, (∀ x, i.map (k.map x) = a.e.map x) ∧
        (∃ v, i.map v = r) ∧
        ∃ Y, ∀ y, (u₀.extension c w).mem y Y ↔ ∃ p, s.filter p ∧ k.map p = y := by
  have sub : E.MemberSubset H (a.e.map s.carrier) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (hit y).mp hy
    exact a.e.mem.mpr (s.generic.proper p hp).1
  obtain ⟨b,p,pair,rd⟩ := tower_filter_and_real_code c w a (stage_small c w s) sub real
  obtain ⟨u₀,k,kg,i,commute,b',_,ib⟩ := tower_cut_contains_sequence_checked c w a (rc_read_binary_l ZE rd)
  let zd := preserves_zf_l (ct_order_l Z u₀.carrier u₀.order) Z u₀.generic
  have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP zd) c.omega
  have code : Rc_read_d J (i.map (k.map c.w)) (i.map b') p := by rwa [commute,ib]
  obtain ⟨Y,v,iy,iv⟩ := joint_code_pull ZE zd i hw pair code
  refine ⟨u₀,k,kg,i,commute,⟨v,iv⟩,Y,fun y => ?_⟩
  rw [←i.mem,iy,hit]
  exact exists_congr fun p => and_congr_right fun _ => by rw [←commute,i.inj.eq_iff]

end UltimateL.Sealing.Levy
