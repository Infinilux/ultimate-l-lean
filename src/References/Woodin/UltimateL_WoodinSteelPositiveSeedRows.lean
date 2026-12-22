import UltimateL_WoodinSteelMovedPositiveTower
import UltimateL_WoodinSteelPointwisePool
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem steel_window_tower_rows {w δ κ L X R A V Y S B i κ' U T T' : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') (uX : M.mem U X)
    (ft : Fn0_d w U T) (iT : Rd_entry_d T T' i) :
    (∀ n v, Rd_entry_d n v T' ↔ ∃ u, Rd_entry_d n u T ∧ Rd_entry_d u v i) ∧
    ∀ W, (∀ b, M.mem b W ↔ ∃ a, M.mem a U ∧ Rd_entry_d a b i) → Fn0_d w W T' := by
  let tr := v_transitive_l I rank
  have wκ := ed_critical_omega_l I Z hw strong.embedding tr strong.transitive strong.critical
  have iw := strong.critical.fixed w wκ
  obtain ⟨_,_,_,_,em,_,_⟩ := strong.models
  obtain ⟨U',_,iU⟩ := em.1.1.2.2 U uX
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have full := spred_delta_l I Z hw strong.embedding tr strong.transitive φ
    (by simp -implicitDefEqProofs [φ]) (fn0_delta_l ..)
    ⟨Fin.cases w (Fin.cases U (fun _ => T)), fun _ => w⟩
    ⟨Fin.cases w (Fin.cases U' (fun _ => T')), fun _ => w⟩
    (Fin.cases iw (Fin.cases iU (fun _ => iT)))
  simp only [schema_read,φ,fn0_sat_l Z.1] at full
  have src : Fn0_d w U' T' := full.mp ft
  have forward {n u v} (nu : Rd_entry_d n u T) (uv : Rd_entry_d u v i) : Rd_entry_d n v T' := by
    have inn := strong.critical.fixed n (strong.critical.ordinal.transitive w wκ n (ft.bound_l nu).1)
    let ψ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
    have h := spred_delta_l I Z hw strong.embedding tr strong.transitive ψ
      (by simp -implicitDefEqProofs [ψ]) (rd_entry0_delta_l ..)
      ⟨Fin.cases n (Fin.cases u (fun _ => T)), fun _ => n⟩
      ⟨Fin.cases n (Fin.cases v (fun _ => T')), fun _ => n⟩
      (Fin.cases inn (Fin.cases uv (fun _ => iT)))
    simp only [schema_read,ψ,rd_entry0_sat_l Z.1] at h
    exact h.mp nu
  have exactRows n v : Rd_entry_d n v T' ↔ ∃ u, Rd_entry_d n u T ∧ Rd_entry_d u v i := by
    refine ⟨fun nv => ?_,fun ⟨_,nu,uv⟩ => forward nu uv⟩
    obtain ⟨u,uu,nu⟩ := ft.2.1 n (src.bound_l nv).1
    obtain ⟨v',_,uv'⟩ := em.1.1.2.2 u (tr U uX u uu)
    exact ⟨u,nu,(fn0_function_l (ZF.modelsKP Z) src).1.2 n v' v (forward nu uv') nv ▸ uv'⟩
  refine ⟨exactRows,fun W Wmem => src.retarget_l (fun n v nv => ?_)⟩
  obtain ⟨u,nu,uv⟩ := (exactRows n v).mp nv
  exact (Wmem v).mpr ⟨u,(ft.bound_l nu).2,uv⟩

include Z in
/-- For the single reflecting graph at this window, all ground branches in a
bounded support use one seed family fixed before the branch. The positive
tower has its actual selected rows in the pointwise image of the complete
pool, not merely in the generally much bigger elementarily moved pool. -/
theorem steel_window_positive_branches {w δ κ L X R A V Y S B i κ' H pool W : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (rL : V_d I L V) (limL : M.IsLimitOrdinal L)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (wH : M.mem w H) (HL : M.mem H L) (wδ : M.mem w δ) (κδ : M.mem κ δ)
    (good : CompletePool (M:=M) w κ pool)
    (pointwise : ∀ b, M.mem b W ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b i) :
    ∃ F, (∀ a u, Rd_entry_d a u F → M.mem u pool) ∧
      (∀ a u v, Rd_entry_d a u F → Rd_entry_d a v F → u = v) ∧
      ∀ f, Fn0_d w H f → ∃ T T',
        Rd_entry_d T T' i ∧ Fn0_d w W T' ∧ Rq_thread_complete_d w κ' T' ∧
        (∀ n v, Rd_entry_d n v T' ↔ M.mem n w ∧ ∃ a u, Fn0_d n H a ∧
          M.MemberSubset a f ∧ Rd_entry_d a u F ∧ Rd_entry_d u v i) := by
  let K := ZF.modelsKP Z
  obtain ⟨D,words⟩ := ZF.fseq_space_exists_l I Z hw H
  let hZF := Z
  obtainₛ G,space := ⟪w ⟶ H⟫ using I
  have Hmem := ZF.v_ordinal_mem_l I Z rL HL
  have wmem := ZF.v_ordinal_mem_l I Z rL (limL.1.transitive H HL w wH)
  have Dmem := ZF.v_fseq_mem_l I Z rL limL hw wmem Hmem words
  have Gmem := ZF.v_function_space_mem_l I Z rL limL Hmem ((limL.1.mem HL).transitive.memberSubset wH) space
  have sub : M.MemberSubset D Y := fun a ad => strong.cover a (v_transitive_l I rL D Dmem a ad)
  have Hk : M.MemberSubset H κ' := fun a ah => strong.above a (limL.1.transitive H HL a ah)
  obtain ⟨F,family⟩ := es_family_exists_l I Z hw words i κ
  obtain ⟨U,ran⟩ := ZF.exists_range_of_setFunction Z I family.1 family.2.1
  have inside : M.MemberSubset U pool := by
    intro u uU
    obtain ⟨a,au⟩ := (ran u).mp uU
    obtain ⟨n,D₀,fa,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim strong.embedding strong.transitive
      strong.critical Hk words sub family au
    obtain ⟨m,mw,fma⟩ := (words a).mp ((family.2.2 a u).mp au).1
    have eq := fa.domain_eq_l Z.1 (fn0_of_function_l K fma)
    exact (good u).mpr ⟨n,D₀,eq.symm ▸ mw,ws,ul,cp⟩
  refine ⟨F,fun a u au => inside u ((ran u).mpr ⟨a,au⟩),family.1.2,fun f ff => ?_⟩
  obtain ⟨T,ft,rows,_,cc⟩ := tower_along_branch Z hw rank lim strong.embedding strong.transitive
    strong.critical Hk words sub space (strong.cover _ Gmem) family ran ff
  have ftP := ft.mono_target_l inside
  have pX := complete_pool_rank Z hw wδ lim rank κδ good
  obtain ⟨T',iT,cc'⟩ := steel_window_moves_complete_tower Z hw rank lim strong pX ftP cc
  obtain ⟨cut,fw⟩ := steel_window_tower_rows Z hw rank strong pX ftP iT
  refine ⟨T,T',iT,fw W pointwise,cc',fun n v => (cut n v).trans ?_⟩
  constructor
  · rintro ⟨u,nu,uv⟩
    obtain ⟨nw,a,fa,af,au⟩ := (rows n u).mp nu
    exact ⟨nw,a,u,fa,af,au,uv⟩
  · rintro ⟨nw,a,u,fa,af,au,uv⟩
    exact ⟨u,(rows n u).mpr ⟨nw,a,fa,af,au⟩,uv⟩

#print axioms steel_window_positive_branches
#print axioms steel_window_tower_rows
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
