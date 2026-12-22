import UltimateL_CaptureRelativize
import YesMetaZFC.Model.Forcing.Extension.Generic

namespace UltimateL.CaptureModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open UltimateL.CoveringInternal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {k : Kind} {δ b θ E F V : M.Domain} {names : List M.Domain} {a : Parameters M}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)


variable {J : kpair_convention_l.Interpretation M}

open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Capture

/-- Simultaneously choose the trace and a closure certificate for all
internal formula codes, even if the support is empty. -/
theorem stationary_closed_trace {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {L S p : M.Domain} (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (sk : SkolemGraph I ω A D T G r) (tuples : Fseq_space_d I ω A L)
    (prod : M.IsCartesianProduct I D T L)
    (stat : Fs_stationary_d I ω X S p) (inside : Sub M X A)
    (size : ∀ t, M.mem t p → Small I k ω δ t) (params : List M.Domain)
    (ha : ∀ y, y ∈ params → M.mem y A) :
    ∃ H t, Sub M H A ∧ Fc_closed_d I ω T G H ∧ Small I k ω δ H ∧
      (∀ y, y ∈ params → M.mem y H) ∧ M.mem t p ∧ Trace M H X t := by
  let Z := ZFC.models_zf_l C
  have seed : ∃ B, Finite_d I ω B ∧ Sub M B A ∧ (∀ y, y ∈ params → M.mem y B) ∧
      ((∃ x, M.mem x X) → ∃ x, M.mem x X ∧ M.mem x B) := by
    by_cases ne : ∃ x, M.mem x X
    · obtain ⟨u,ux⟩ := ne
      obtain ⟨B,f,read⟩ := finite_names I Z hw (u :: params)
      refine ⟨B,f,fun y hy => ?_,fun y hy => (read y).mpr (.tail u hy),
        fun _ => ⟨u,ux,(read u).mpr (.head _)⟩⟩
      rcases List.mem_cons.mp ((read y).mp hy) with rfl|h
      · exact inside _ ux
      · exact ha _ h
    · obtain ⟨B,f,read⟩ := finite_names I Z hw params
      exact ⟨B,f,fun y hy => ha y ((read y).mp hy),fun y hy => (read y).mpr hy,
        fun h => (ne h).elim⟩
  obtain ⟨B,finite,ba,named,hit⟩ := seed
  have count := ZF.finite_countable_l I Z hw finite
  have bs : Small I k ω δ B := by
    cases k with
    | full => exact strict_of_bound Z card above count
    | countable => exact count
  have trace : ∃ t, M.mem t p ∧ ∀ H, Fc_seed_d I ω A T G B t H → Trace M H X t := by
    by_cases ne : ∃ x, M.mem x X
    · obtain ⟨u,ux,ub⟩ := hit ne
      obtain ⟨_,_,prod',fn,eq⟩ := ft_rules_l I C hw tuples prod sk.fn sk.count
        ba count inside ub ux stat.1
      obtain ⟨F,ff,refineClosed⟩ := fc_scalar_l I Z hw stat.1 prod' fn
      obtain ⟨t,tp,closed⟩ := stat.2.2.2 F ff
      have tx := stat.2.1 t tp
      exact ⟨t,tp,fun H h => eq t H tx (refineClosed t tx closed) h⟩
    · obtain ⟨t,tp⟩ := stat.2.2.1
      exact ⟨t,tp,fun _ _ x => ⟨fun h => (ne ⟨x,stat.2.1 t tp x h⟩).elim,
        fun h => (ne ⟨x,h.2⟩).elim⟩⟩
  obtain ⟨t,tp,exactTrace⟩ := trace
  obtain ⟨U,un⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B t
  have ua : M.MemberSubset U A := fun x h =>
    ((un x).mp h).elim (ba x) (fun hx => inside x (stat.2.1 t tp x hx))
  have us := small_pair_union Z hw above card bs (size t tp) un
  obtain ⟨_,_,H,_,_,_,_,_,hull⟩ := ZF.fc_hull_chain_l I Z hw (T := T) sk.fn ua
  have bh : Sub M B H := fun x h => hull.1 x ((un x).mpr (Or.inl h))
  have th : Sub M t H := fun x h => hull.1 x ((un x).mpr (Or.inr h))
  refine ⟨H,t,hull.2.1,hull.2.2.1,sk.small_hull C hw above card us hull,
    fun y hy => bh y (named y hy),tp,exactTrace H ⟨bh,th,hull.2.1,hull.2.2.1,?_⟩⟩
  intro Y by' ty cy
  exact hull.2.2.2 Y (fun x h => ((un x).mp h).elim (by' x) (ty x)) cy

variable {P : M.Domain} (C' : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l C'
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C'))

/-- Footnote 8 on the actual internal carrier, with arbitrary finite
parameters retained in the chosen initial condition. -/
theorem named_initial (data : a.Data I₀)
    (strong : M.IsStrongLimitCardinal I₀ a.delta)
    (up : a.Upper I₀ W P R) (v : Fin n → M.Domain) (hv : ∀ i, M.mem (v i) a.high) :
    ∃ X, M.mem X P ∧ Captures M X a.p ∧ ∀ i, M.mem (v i) X := by
  have tr := v_transitive_l I₀ data.highRank
  have pa := data.highInside a.p (by simp [Parameters.highNames])
  obtain ⟨_,_,_,_,sk,tuples,prod,cert⟩ := skolem_exists I₀ C' up.isOmega tr
    ⟨a.p,pa⟩ (relation_subset Z₀ up.limit data.highRank up.coded)
  obtain ⟨_,U,_,un,stat⟩ := data.towerData.carrier.refines.valid a.p data.condition
  have inside : Sub M U a.high := by
    intro x xu
    obtain ⟨y,yp,xy⟩ := (un x).mp xu
    exact tr y (tr _ pa y yp) x xy
  have high (x) (h : x ∈ List.ofFn v ++ a.highNames) : M.mem x a.high := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hv i
    · exact data.highInside _ h
  obtain ⟨X,t,xa,closed,size,named,tp,trace⟩ :=
    stationary_closed_trace C' up.isOmega data.above data.regular.isCardinal sk tuples prod stat inside
      (condition_small C' up.isOmega data.above data.regular strong data.towerData.rank
        data.towerData.carrier data.condition) _ high
  exact ⟨X,(up.carrier X).mpr ⟨cert X xa closed,fun y h =>
    named y (List.mem_append_right _ h),size⟩,⟨U,t,un,trace,tp⟩,
    fun i => named _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

theorem named_initial_generic (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (data : a.Data I₀)
    (strong : M.IsStrongLimitCardinal I₀ a.delta)
    (up : a.Upper I₀ W P R) (v : Fin n → M.Domain) (hv : ∀ i, M.mem (v i) a.high) :
    ∃ K, Generic_d M P R P K ∧ ∃ X, K X ∧ Captures M X a.p ∧ ∀ i, M.mem (v i) X := by
  obtain ⟨X,xp,cap,pars⟩ := named_initial C' data strong up v hv
  obtain ⟨K,gen,kx⟩ := internal_generic_l up.order enum onto xp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z₀) P (eq ▸ xp))
  exact ⟨K,gen,X,kx,cap,pars⟩

end UltimateL.CaptureModel
