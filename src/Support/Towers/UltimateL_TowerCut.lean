import UltimateL_TowerFragments
import UltimateL_WoodinLimit
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- High lower towers that are *really generic* need not be guessed or
postulated. The set of compatible SH14 conditions above any fixed cutoff
is predense in the single countable tower on the Woodin limit. -/
theorem tower_fragments {ω δ W P R β : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega ω) (wd : Woodin_d I δ)
    (cof : ∀ x, M.mem x δ → ∃ y, M.mem y δ ∧ M.mem x y ∧ Woodin_d I y)
    (rank : V_d I δ W) (carrier : Ct_carrier_d I ω W P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (g : Generic_d M P R P G) (bd : M.mem β δ) :
    ∃ κ V Q S, M.mem β κ ∧ M.mem κ δ ∧ Woodin_d I κ ∧ V_d I κ V ∧
      Ct_carrier_d I ω V Q ∧
      (∀ p q, Entry_d M p q S ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d (M:=M) p q) ∧
      Cond_order_d M Q S Q ∧ Generic_d M Q S Q (fun p => M.mem p Q ∧ G p) := by
  obtain ⟨w,_,hw',wd',reg,_,_,_⟩ := wd
  have eq := hw'.eq_l Z.1 hw
  subst w
  have od := reg.isCardinal.1
  have lim := reg.isLimitOrdinal
  obtainₛ D, law := ⟪c ∈ P | ∃ a ∈ P, Ft_le_d(c,a) ∧ ∃ U K η i κ V,
    β ∈ κ ∧ κ ∈ δ ∧ woodin_sat_l(κ) ∧ v_sat_l(κ,V) ∧
    Formula.satisfies_isUnion_iff(U,a) ∧ Formula.satisfies_isPowerSet_iff(U,K) ∧
    V ⊆ K ∧ rd_entry0_sat_l(i,κ,η) ∧ ∀ x ∈ a, Sh14_d(ω,η,U,x)⟫ using I
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨c,gc,hc⟩ := g.meets p gp D (by
    intro b hb
    have cond := (carrier b).mp hb.1
    obtain ⟨α,Y,ad,ry,by'⟩ := (ZF.v_limit_mem_l I Z rank lim.2.2 b).mp cond.1.1
    obtain ⟨γ,gd,ab,bb⟩ : ∃ γ, M.mem γ δ ∧ M.MemberSubset α γ ∧ M.MemberSubset β γ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem ad) (od.mem bd) with eq|lt|gt
      · subst α; exact ⟨β,bd,fun _ h => h,fun _ h => h⟩
      · exact ⟨β,bd,(od.mem bd).transitive α lt,fun _ h => h⟩
      · exact ⟨α,ad,fun _ h => h,(od.mem ad).transitive β gt⟩
    obtain ⟨η,o,κ,seq,empty,first,gk,under⟩ := wd_bounded_sequence_l I Z hw od gd cof
    obtainₛ L, ran := ⟪ranₛ(η)⟫ via seq.function, seq.domain
    have fn : M.IsSetFunctionFromTo I η ω L :=
      ⟨seq.function,seq.domain,fun i hi => by
        obtain ⟨x,e⟩ := (seq.domain i).mp hi
        exact ⟨x,(ran x).mpr ⟨i,e⟩,e⟩⟩
    have ld : M.MemberSubset L δ := by
      intro x hx
      obtain ⟨i,e⟩ := (ran x).mp hx
      exact under i x e
    obtain ⟨ξ,xd,ub⟩ :=
      (reg.range_bounded_of_domain_mem Z I wd' (fn.mono_target_l I ld) ran).exists_bound
    obtain ⟨ρ,rd,xr,_,K,_,_,regR,_,rK,_⟩ := cof ξ xd
    have bound i x (e : Rd_entry_d i x η) : M.mem x ρ := by
      have xl := (ran x).mpr ⟨i,e⟩
      exact (ub x xl).elim (fun eq => eq.symm ▸ xr) (fun h => (od.mem rd).transitive ξ xr x h)
    have wk := seq.woodin o κ first
    obtain ⟨_,V,_,_,regK,_,rV,_⟩ := seq.woodin o κ first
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
    have dp := (carrier d).mpr h
    have vk := ZF.v_mono_l I Z rV rK (regR.isCardinal.1.transitive κ (bound o κ first))
    exact ⟨d,⟨dp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ dp),
      (order d b).mpr ⟨dp,hb.1,db⟩⟩,(law d).mpr ⟨dp,a,(carrier a).mpr valid,da,U,K,η,o,κ,V,
      get bd bb,under o κ first,wk,rV,union,power,vk,first,fun x hx => (cover x).mp hx⟩⟩)
  obtain ⟨cp,a,ap,ca,U,K,η,i,κ,V,bk,kd,wk,rv,ua,pow,vk,e,mem⟩ := (law c).mp hc
  have ga := g.upward c a gc ap ((order c a).mpr ⟨cp,ap,ca⟩)
  obtain ⟨_,_,_,_,regK,_,_,_⟩ := (id wk)
  obtain ⟨Q,S,small,read,pos,_⟩ := ct_rank_exists_l C hw regK.isLimitOrdinal rv
  exact ⟨κ,V,Q,S,bk,kd,wk,rv,small,read,pos,
    ct_restrict_sh14 C hw rank carrier order g ga ua mem pow e regK.isLimitOrdinal rv vk
      (ZF.v_mono_l I Z rv rank (od.transitive κ kd)) small read⟩

/-- A genuine smaller Woodin-height tower whose generic is a literal
restriction of that in the original window. -/
structure TowerCut (c : Context.{u}) (s : Window c) where
  κ : c.M.Domain
  lt : c.M.mem κ c.δ
  wd : Woodin_d (pairs c.C) κ
  V : c.M.Domain
  rank : V_d (pairs c.C) κ V
  Q : c.M.Domain
  S : c.M.Domain
  carrier : Ct_carrier_d (pairs c.C) c.w V Q
  order : ∀ p q, Entry_d c.M p q S ↔ c.M.mem p Q ∧ c.M.mem q Q ∧ Ft_le_d (M:=c.M) p q
  generic : Generic_d c.M Q S Q (fun p => c.M.mem p Q ∧ s.J p)

theorem TowerCut.unbounded (c : Context.{u}) (s : Window c) {β} (bd : c.M.mem β c.δ) :
    ∃ u : TowerCut c s, c.M.mem β u.κ := by
  obtain ⟨κ,V,Q,S,bk,kd,wk,rv,small,read,_,g⟩ :=
    tower_fragments c.C c.omega (SC.woodin (C:=c.C) c.sc c.pc)
      (SC.woodin_limit (C:=c.C) c.sc c.pc) s.rank s.carrier s.order s.generic bd
  exact ⟨⟨κ,kd,wk,V,rv,Q,S,small,read,g⟩,bk⟩

end UltimateL.Sealing
