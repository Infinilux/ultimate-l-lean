import UltimateL_TowerCut
import UltimateL_WoodinSteelOuterSchedule
import YesMetaZFC.Tactic.Witness.Let

/-! A single high generic can produce a cofinal catalog of actual
Woodin-sized countable tower restrictions. The catalog is a checked
*ground relation of potential certificates*, not a guessed sequence of
generics. Its positive rows are picked out by the one actual filter. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate SteelCut / steelCut_m (w δ a κ) in M using I, Z.1 :=
  ⟪κ ∈ δ ∧ woodin_sat_l(κ) ∧ ∃ V U K η i,
    v_sat_l(κ,V) ∧ Formula.satisfies_isUnion_iff(U,a) ∧
    Formula.satisfies_isPowerSet_iff(U,K) ∧ V ⊆ K ∧
    rd_entry0_sat_l(i,κ,η) ∧ ∀ x ∈ a, Sh14_d(w,η,U,x)⟫

section Ground
variable {w δ W P R : M.Domain}
  (hw : M.IsOmega w) (above : M.mem w δ) (reg : M.IsRegularCardinal I δ)
  (cof : ∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ Woodin_d I y)
  (rank : V_d I δ W) (carrier : Ct_carrier_d I w W P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)

set_option maxHeartbeats 1300000 in
include hw above reg cof rank carrier in
private theorem steel_cut_is_dense {β b : M.Domain} (bd : M.mem β δ) (bp : M.mem b P) :
    ∃ d a κ, M.mem d P ∧ M.mem a P ∧ Ft_le_d d b ∧ Ft_le_d d a ∧
      M.mem β κ ∧ SteelCut C w δ a κ := by
  have od := reg.isCardinal.1
  have lim := reg.isLimitOrdinal
  have cond := (carrier b).mp bp
  obtain ⟨α,Y,ad,ry,by'⟩ := (ZF.v_limit_mem_l I Z rank lim.2.2 b).mp cond.1.1
  obtain ⟨γ,gd,ab,bb⟩ : ∃ γ, M.mem γ δ ∧ M.MemberSubset α γ ∧ M.MemberSubset β γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem ad) (od.mem bd) with eq|lt|gt
    · subst α; exact ⟨β,bd,fun _ h => h,fun _ h => h⟩
    · exact ⟨β,bd,(od.mem bd).transitive α lt,fun _ h => h⟩
    · exact ⟨α,ad,fun _ h => h,(od.mem ad).transitive β gt⟩
  obtain ⟨η,o,κ,seq,empty,first,gk,under⟩ := wd_bounded_sequence_l I Z hw od gd cof
  obtainₛ L, ran := ⟪ranₛ(η)⟫ via seq.function, seq.domain
  have fn : M.IsSetFunctionFromTo I η w L :=
    ⟨seq.function,seq.domain,fun i hi => by
      obtain ⟨x,e⟩ := (seq.domain i).mp hi
      exact ⟨x,(ran x).mpr ⟨i,e⟩,e⟩⟩
  have ld : M.MemberSubset L δ := by
    intro x hx
    obtain ⟨i,e⟩ := (ran x).mp hx
    exact under i x e
  obtain ⟨ξ,xd,ub⟩ := (reg.range_bounded_of_domain_mem Z I above (fn.mono_target_l I ld) ran).exists_bound
  obtain ⟨ρ,rd,xr,_,K,_,_,regR,_,rK,_⟩ := cof ξ xd
  have bound i x (e : Rd_entry_d i x η) : M.mem x ρ := by
    have xl := (ran x).mpr ⟨i,e⟩
    exact (ub x xl).elim (fun eq => eq.symm ▸ xr) (fun h => (od.mem rd).transitive ξ xr x h)
  have wk := seq.woodin o κ first
  obtain ⟨_,V,_,_,regK,_,rV,_⟩ := (id wk)
  have inc i j x y (s : M.SuccessorOf j i) := seq.increasing i j x y s.predecessor_mem
  obtain ⟨U,a,power,valid,union,cover,comp⟩ :=
    sh14_condition_l C hw fn seq.woodin inc empty first rV regR.isLimitOrdinal rK bound lim rank rd
  have get {v} (vd : M.mem v δ) (vg : M.MemberSubset v γ) : M.mem v κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem vd) (od.mem gd) with h|h|h
    · exact h.symm ▸ gk
    · exact regK.isCardinal.1.transitive γ gk v h
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (vg γ h)).elim
  have bv := v_transitive_l I rV Y (ZF.v_mem_l I Z ry rV (get ad ab)) b by'
  obtain ⟨d,h,da,db⟩ := comp b ⟨⟨bv,cond.1.2⟩,cond.2⟩
  have vk := ZF.v_mono_l I Z rV rK (regR.isCardinal.1.transitive κ (bound o κ first))
  exact ⟨d,a,κ,(carrier d).mpr h,(carrier a).mpr valid,db,da,get bd bb,
    under o κ first,wk,V,U,K,η,o,rV,union,power,vk,first,fun x hx => (cover x).mp hx⟩

set_option maxHeartbeats 1300000 in
include hw above reg cof rank carrier order in
/-- This ground relation contains only genuine SH14 certificates. Any
generic on the one original upper countable tower selects cofinally many
rows, and every selected row gives genericity of that literal restriction. -/
theorem steel_good_cut_catalog :
    ∃ J : M.Domain,
      (∀ {G : M.Domain → Prop}, Generic_d M P R P G →
        ∀ β, M.mem β δ → ∃ κ a, M.mem κ δ ∧ M.mem β κ ∧ G a ∧ Rd_entry_d κ a J) ∧
      ∀ {G : M.Domain → Prop}, Generic_d M P R P G →
        ∀ κ a, G a → Rd_entry_d κ a J → M.mem κ δ ∧ Woodin_d I κ ∧
          ∃ V Q S, V_d I κ V ∧ M.mem V W ∧ M.mem Q W ∧ M.mem S W ∧
            Ct_carrier_d I w V Q ∧
            (∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M:=M) p q) ∧
            Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) := by
  obtain ⟨T,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) δ P
  obtainₛ J, _rel, readJ := ⟪κ, a ∈ T | κ ∈ δ ∧ a ∈ P ∧ SteelCut(w,δ,a,κ)⟫ using I
  have rel κ a : Rd_entry_d κ a J ↔ M.mem κ δ ∧ M.mem a P ∧ SteelCut C w δ a κ :=
    ⟨fun h => ((readJ κ a).mp h).2.2,
      fun h => (readJ κ a).mpr ⟨(join κ).mpr (.inl h.1),(join a).mpr (.inr h.2.1),h⟩⟩
  refine ⟨J,?_,?_⟩
  · intro G g β bδ
    obtainₛ D, law := ⟪d ∈ P | ∃ a ∈ P, ∃ κ ∈ δ, β ∈ κ ∧
      rd_entry0_sat_l(κ,a,J) ∧ Ft_le_d(d,a)⟫ using I
    obtain ⟨p,gp⟩ := g.inhabited
    obtain ⟨d,gd,dd⟩ := g.meets p gp D (by
      intro b hb
      obtain ⟨d,a,κ,dp,ap,db,da,bk,cut⟩ :=
        steel_cut_is_dense C hw above reg cof rank carrier bδ hb.1
      exact ⟨d,⟨dp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ dp),
        (order d b).mpr ⟨dp,hb.1,db⟩⟩,(law d).mpr
        ⟨dp,a,ap,κ,cut.1,bk,(rel κ a).mpr ⟨cut.1,ap,cut⟩,da⟩⟩)
    obtain ⟨dp,a,ap,κ,kδ,bk,ka,da⟩ := (law d).mp dd
    exact ⟨κ,a,kδ,bk,g.upward d a gd ap ((order d a).mpr ⟨dp,ap,da⟩),ka⟩
  · intro G g κ a ga ka
    obtain ⟨_,_,kδ,wk,V,U,K,η,i,rV,ua,pow,vk,edge,cap⟩ := (rel κ a).mp ka
    obtain ⟨V',Q,S,rV',vW,qW,sW,small,read⟩ :=
      steel_checkpoint_stays_in_ground_rank C reg.isLimitOrdinal rank kδ
    have eq := ZF.v_unique_l I Z rV' rV
    subst V'
    obtain ⟨_,_,_,_,regK,_,_,_⟩ := (id wk)
    exact ⟨kδ,wk,V,Q,S,rV,vW,qW,sW,small,read,
      ct_restrict_sh14 C hw rank carrier order g ga ua cap pow edge regK.isLimitOrdinal rV vk
        (ZF.v_mono_l I Z rV rank (reg.isCardinal.1.transitive κ kδ)) small read⟩

#print axioms steel_good_cut_catalog
end Ground
end UltimateL.Intro.WeakCollapse
