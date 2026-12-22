import UltimateL_CaptureStationary
import UltimateL_CaptureNamed
import UltimateL_CaptureTuples

/-!
# Claim 2.8.1 for arbitrary ZFC models

We need only a transitive copy of a large rank in the target model, not
a transitive inclusion of the entire target into the source universe.
Use an internally computed rank-level hull and induction on internal
finite sequences, to remove the ω-standardness condition.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ R b B E a S X A θ D T G W : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


variable {C : M.Models ZFC}
local notation "I₀" => pairs(C)

theorem large_rank_skolem {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (C : M.Models ZFC) (hw : M.IsOmega ω) (W f B : M.Domain) :
    ∃ α A D T G S, V_d I α A ∧ M.mem f A ∧ M.mem B A ∧
      SkolemGraph I ω A D T G (fun x y => Rd_entry_d x y W) ∧
      Fseq_space_d I ω A S ∧ M.IsCartesianProduct I D T S ∧
      ∀ H, Sub M H A → Fc_closed_d I ω T G H → InternalElem I ω A W H := by
  let Z := ZFC.models_zf_l C
  obtain ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP Z) f B
  obtain ⟨q,hq⟩ := KP.exists_pair (ZF.modelsKP Z) W p
  obtain ⟨α,A,rank,qa⟩ := ZF.v_cover_l I Z q
  have tr := v_transitive_l I rank
  have pa := tr q qa p ((hq _).mpr (Or.inr rfl))
  have wa := tr q qa W ((hq _).mpr (Or.inl rfl))
  obtain ⟨D,T,G,S,op,seq,prod,int⟩ := skolem_exists I C hw tr ⟨q,qa⟩ (tr W wa)
  exact ⟨α,A,D,T,G,S,rank,tr p pa f ((hp _).mpr (Or.inl rfl)),
    tr p pa B ((hp _).mpr (Or.inr rfl)),op,seq,prod,int⟩

/-- The small family of nonextendible subsets is nonstationary. -/
theorem supercompact_nonstationary_internal
    (sc : Intro.SupercompactAt I₀ κ)
    (top : V_d I₀ θ T) (lim : M.IsLimitOrdinal θ) (bt : M.mem B T)
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (wb : Sub M W B)
    (pred : TowerPredense I₀ k ω R E)
    (bad : NativeBad I₀ k ω κ B W E a) :
    ¬Fs_stationary_d I₀ ω B S a := by
  intro stat
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  have rb : Sub M R B := fun x hx => (pow x).mpr (v_transitive_l I₀ vr x hx)
  have kb : M.mem κ B := (pow κ).mpr (fun _ h => ZF.v_ordinal_mem_l I₀ Z vr h)
  obtain ⟨PB,pw⟩ := ZF.exists_powerSet Z B
  have at' := v_subset_mem_l I₀ top (v_power_mem_l I₀ top lim bt pw)
    (B := a) (fun t ht => (pw _).mpr (stat.2.1 _ ht))
  obtain ⟨N,CN,j,s,h⟩ := supercompact_seed C sc T
  let ZN := ZFC.models_zf_l CN
  let L := ZF.modelsKP ZN
  let J := kp_pair_l L
  obtain ⟨W',π,σ,c,d⟩ := h.cut (v_transitive_l I₀ top)
  have rt := d.source _ bt R ((pow R).mpr (fun _ hx => hx))
  have dt := d.source _ bt _ kb
  have wr := ZF.v_ordinal_mem_l I₀ Z vr above
  have wt := d.source _ rt _ wr
  have el : Elementary M N j := h.el
  have oldRank := d.rank Z ZN top lim dt rt vr
  have moved := d.moved h sc vr rt dt
  obtain ⟨f,ff,restrict⟩ := d.restriction ZN h bt
  have map : ∀ x, M.mem x B → ∀ y, N.PairMember J (c x) y f ↔ j x = y := by
    intro x xb y
    have xt := d.source _ bt _ xb
    have e := (d.collapse.converse _ _).mpr (d.graph x xt)
    exact ⟨fun he => d.collapse.inverse_eq e ((restrict _ _).mp he).2,
      fun eq => (restrict _ _).mpr ⟨(d.mem xt bt).mpr xb,eq ▸ e⟩⟩
  have rb₀ := (d.sub rt bt).mpr rb
  have crit : N.PairMember J (c κ) (j κ) f := (map κ kb _).mpr rfl
  have fixed : ∀ x, N.mem x (c R) → N.PairMember J x x f := by
    intro x hx
    obtain ⟨a',ar,rfl⟩ := (d.at_mem rt _).mp hx
    exact (map _ (rb _ ar) _).mpr (d.fixed h sc vr rt ar).symm
  have reflects : ∀ x y u v, N.PairMember J x y f → N.PairMember J u v f →
      N.mem y v → N.mem x u := by
    intro x y u v e e' yv
    obtain ⟨x',xb,rfl⟩ := (d.at_mem bt _).mp (ff.input_mem_of_pairMember e)
    obtain ⟨u',ub,rfl⟩ := (d.at_mem bt _).mp (ff.input_mem_of_pairMember e')
    rw [← (map _ xb _).mp e,← (map _ ub _).mp e'] at yv
    exact (d.mem (d.source _ bt _ xb) (d.source _ bt _ ub)).mpr ((el.mem _ _).mp yv)
  have ωeq := d.fixed h sc vr rt wr
  have nw := el.omega hw
  have nr := el.regular K L reg
  have nv := el.rank K L vr
  have bv := v_power_mem_l J nv nr.isLimitOrdinal
    (ZF.v_mem_l J ZN oldRank nv moved) (d.power Z ZN top rt bt pow)
  obtain ⟨P,_,tower⟩ := tower_exists CN k nw nr.isLimitOrdinal nv
  have small : ∀ m, M.mem m a → Small I₀ k ω κ m := fun m hm => ((bad m).mp hm).2.1
  obtain ⟨ap,ua⟩ := d.old_condition Z ZN top lim hw wt bt at'
    (ωeq.symm ▸ nw) nv nr.isLimitOrdinal bv (ωeq.symm ▸ tower.carrier) stat small
  have nb := v_transitive_l J (el.rank K L vb)
  obtain ⟨S',F,_,fg,internal⟩ := scalar_elementarity J CN nw nb
    ⟨j κ, (el.mem _ _).mpr kb⟩ (el.sub wb)
  obtain ⟨p,hp⟩ := KP.exists_pair L F f
  obtain ⟨α,A,D,T',G,Q,va,pa,bA,sk,seq,prod,_⟩ := large_rank_skolem J CN nw F p (j B)
  have ta := v_transitive_l J va
  have fa := ta _ pa f ((hp _).mpr (Or.inr rfl))
  have Fa := ta _ pa F ((hp _).mpr (Or.inl rfl))
  obtain ⟨m,H,Y,ma,eh,fh,tr,_,sy,ext,cap⟩ := target_witness CN nw ((el.mem _ _).mpr above) nr
    (el.strongLimit K L strong) oldRank nv rb₀ (el.sub rb) bA ta
    sk seq prod tower.carrier (el.predense K L pred) ap ua fa ff crit reflects fixed Fa
  obtain ⟨z,za,rfl⟩ := (d.at_mem at' _).mp ma
  have zt := d.source _ at' _ za
  obtain ⟨mb,sm,no⟩ := (bad _).mp za
  apply no
  apply (native_image el K L k ω κ B W E z).mp
  refine ⟨Y,internal Y tr.right (closed_trace_internal ZN nw va eh fh fg tr),sy,ext _ ?_,cap⟩
  have ini : ∀ ν, M.mem ν κ → ∀ y, N.mem y (j ν) → ∃ x, j x = y := by
    intro ν nk y yn
    have lt : M.CardinalLess I₀ ν κ :=
      ⟨ZF.exists_inclusionInjection Z I₀ (reg.isCardinal.1.transitive ν nk),
        reg.isCardinal.2 ν nk⟩
    obtain ⟨x,_,eq⟩ := (h.full ν lt y).mp yn
    exact ⟨x,eq⟩
  intro y
  rw [el.small_image K L Z reg.isCardinal.1 above ini sm]
  constructor
  · rintro ⟨x,xz,eq⟩
    exact ⟨c x,(d.at_mem zt _).mpr ⟨x,xz,rfl⟩,(map _ (mb _ xz) _).mpr eq⟩
  · rintro ⟨x,xz,e⟩
    obtain ⟨w,wz,rfl⟩ := (d.at_mem zt _).mp xz
    exact ⟨w,wz,(map _ (mb _ wz) _).mp e⟩

end UltimateL.CaptureModel
