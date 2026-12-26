import UltimateL_WoodinSteelGoodCutCatalog
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # Schedule actual restrictions of one accepted tower filter

In a comparison containing the old tower generic as a set and which
counts the height, pick a single internal ω-long strictly cofinal list
of good cuts. Each corresponding filter is the literal restriction of
the one original generic, and their union recovers it. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v
variable (c : Sealing.Context.{u}) (w : Window c) {F : Structure.{v}}
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem steel_schedule_actual_restrictions (ZF₀ : F.Models ZF) (e : FullMap c.M F) {H : F.Domain}
    (hit : ∀ x, F.mem x H ↔ ∃ p, w.J p ∧ e.map p = x)
    (small : F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) (e.map c.δ) (e.map c.w)) :
    ∃ A η : F.Domain,
      F.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZF₀)) η (e.map c.w) A ∧
      F.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP ZF₀)) η (e.map c.w) (e.map c.δ) ∧
      (∀ i β, Rd_entry_d i β η → ∃ k : TowerCut c w, e.map k.κ = β) ∧
      (∀ p, w.J p → ∃ i β, Rd_entry_d i β η ∧
        ∀ k : TowerCut c w, e.map k.κ = β → c.M.mem p k.Q) ∧
      ∀ i β, Rd_entry_d i β η → ∀ k : TowerCut c w, e.map k.κ = β →
        ∃ L : F.Domain, (∀ x, F.mem x L ↔ F.mem x H ∧ F.mem x (e.map k.Q)) ∧
          ∀ p, F.mem (e.map p) L ↔ c.M.mem p k.Q ∧ w.J p := by
  let IF := kp_pair_l (ZF.modelsKP ZF₀)
  have wd := SC.woodin (C:=c.C) c.sc c.pc
  obtain ⟨v,_,hv,low,reg,_,_,_⟩ := wd
  have eq := hv.eq_l Z.1 c.omega
  subst v
  obtain ⟨J,cof,rows⟩ := steel_good_cut_catalog c.C c.omega low reg (SC.woodin_limit (C:=c.C) c.sc c.pc)
    w.rank w.carrier w.order
  let δ' := e.map c.δ
  let J' := e.map J
  obtainₛ A,read := ⟪x ∈ δ' | ∃ a ∈ H, Rd_entry_d(x,a,J')⟫
  have pair κ a := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZF₀.1 κ a J
  have type {x : F.Domain} (xA : F.mem x A) : ∃ κ a, e.map κ = x ∧ w.J a ∧ Rd_entry_d κ a J := by
    obtain ⟨xd,a',ha,edge⟩ := (read x).mp xA
    obtain ⟨κ,_,rfl⟩ := (e.full c.δ x).mp xd
    obtain ⟨a,ja,rfl⟩ := (hit a').mp ha
    exact ⟨κ,a,rfl,ja,(pair κ a).mpr edge⟩
  have coF : F.IsCofinalSubset A (e.map c.δ) := by
    have lim := (image_limit_kp_iff_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP ZF₀)).mp reg.isLimitOrdinal
    refine ⟨lim,fun x hx => ((read x).mp hx).1,fun x => ⟨?_,?_⟩⟩
    · intro xd
      obtain ⟨γ,γd,rfl⟩ := (e.full c.δ x).mp xd
      obtain ⟨κ,a,kd,gk,ok,row⟩ := cof w.generic γ γd
      exact ⟨e.map κ,(read _).mpr ⟨e.mem.mpr kd,e.map a,(hit _).mpr ⟨a,ok,rfl⟩,(pair _ _).mp row⟩,e.mem.mpr gk⟩
    · rintro ⟨y,yA,xy⟩
      exact lim.1.transitive y ((read y).mp yA).1 x xy
  have ωF := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZF₀) c.omega
  obtain ⟨a,ha,_⟩ := (coF.2.2 (e.map c.w)).mp (e.mem.mpr low)
  obtain ⟨f,af⟩ := ZF.exists_inclusionInjection ZF₀ IF coF.2.1
  obtain ⟨g,ag⟩ := small
  obtain ⟨η,fn,ss,_⟩ := ZF.cc_strict_cofinal_from_l IF ZF₀ ωF coF
    (ZF.exists_compositionInjection ZF₀ IF af ag) ha
  refine ⟨A,η,fn,ss,?_,?_,?_⟩
  · intro i β ib
    obtain ⟨κ,a,kβ,ga,ka⟩ := type (fn.output_mem_of_pairMember ib)
    obtain ⟨kd,wk,V,Q,S,rank,_,_,_,car,order,gen⟩ := rows w.generic κ a ga ka
    exact ⟨⟨κ,kd,wk,V,rank,Q,S,car,order,gen⟩,kβ⟩
  · intro p gp
    have cond := (w.carrier p).mp (w.generic.proper p gp).1
    obtain ⟨θ,V,θd,Vr,pV⟩ := (ZF.v_limit_mem_l I Z w.rank reg.isLimitOrdinal.2.2 p).mp cond.1.1
    obtain ⟨rng,ran,un⟩ := ss.2.2.1.2.2
    obtain ⟨β,bR,eb⟩ := (un (e.map θ)).mp (e.mem.mpr θd)
    obtain ⟨i,ib⟩ := (ran β).mp bR
    refine ⟨i,β,ib,fun k kβ => ?_⟩
    have θk := e.mem.mp (kβ.symm ▸ eb)
    have pLow := (v_transitive_l I k.rank) V (ZF.v_mem_l I Z Vr k.rank θk) p pV
    exact (k.carrier p).mpr ⟨⟨pLow,cond.1.2⟩,cond.2⟩
  · intro _ _ _ k _
    obtain ⟨L,readL⟩ := KP.intersection_exists_d (ZF.modelsKP ZF₀) H (e.map k.Q)
    refine ⟨L,readL,fun p => ?_⟩
    have eqG : F.mem (e.map p) H ↔ w.J p := (hit _).trans
      ⟨fun ⟨q,gq,eq⟩ => e.inj eq ▸ gq,fun gp => ⟨p,gp,rfl⟩⟩
    exact (readL _).trans ((and_congr eqG e.mem).trans and_comm)

#print axioms steel_schedule_actual_restrictions
end UltimateL.Intro.WeakCollapse
