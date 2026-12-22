import UltimateL_WoodinSharedCutSelection
import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # Size and name budgets for Wilson's arbitrary canonical probe

A probe height may be chosen in the actual ordinary extension. It is
still an old ordinal. One inaccessible ground budget above that height
and the size of the ordinary carrier remains inaccessible after the
ordinary forcing. This gives an actual size bound for the canonical
probe, while a single larger seed cut can contain the required names
and parameters. No complementing trees are assumed or constructed here.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.CoveringInternal UltimateL.Prelim
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Bound an actual internal packet, without treating an external tuple
of parameters as if it were already a single internal set. -/
theorem inaccessible_packet_rank (high : UnboundedInaccessibles C)
    {A : M.Domain} : ∃ θ T, M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧
      V_d I θ T ∧ M.mem A T := by
  obtain ⟨α,V,vr,h⟩ := ZF.v_cover_l I Z A
  obtain ⟨θ,αθ,reg,strong⟩ := high α (v_ordinal_l I vr)
  obtain ⟨T,tr⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  exact ⟨θ,T,reg,strong,tr,v_transitive_l I tr V (ZF.v_mem_l I Z vr tr αθ) A h⟩

section Ordinary
variable {ω B R z : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z) (g : Generic_d M B R z G)
local_alias "E" => extension_l M Z B R z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
include O g

/-- The same checked μ is an infinite cardinal for the common-stage
lemma and an upper bound for every actual presentation of the canonical
collapse at κ. This takes κ from the extension, not as a chosen ground
ordinal. The ground rank μ also contains the ordinary carrier. -/
theorem canonical_probe_budget_in_extension (high : UnboundedInaccessibles C)
    (hw : M.IsOmega ω) (κ : E.Domain) (ok : E.IsOrdinal κ) :
    ∃ (_e : FullMap M E),
      let e := _e
      (∀ a, Gval_d M B R z G a (e.map a)) ∧
      ∃ (α μ V ν : M.Domain), e.map α = κ ∧ M.IsOrdinal α ∧ M.mem α μ ∧
        M.mem ω μ ∧ M.mem ν μ ∧ M.CardinalLessOrEqual I B ν ∧
        M.IsRegularCardinal I μ ∧ M.IsStrongLimitCardinal I μ ∧ V_d I μ V ∧ M.mem B V ∧
        E.mem κ (e.map μ) ∧ E.IsOmega (e.map ω) ∧
        E.IsRegularCardinal J (e.map μ) ∧ E.IsStrongLimitCardinal J (e.map μ) ∧
        E.IsInfiniteCardinal J (e.map ω) (e.map μ) ∧
        ∀ P, Fseq_space_d J (e.map ω) κ P → E.CardinalLessOrEqual J P (e.map μ) := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨e,ec,ef,ei,eo⟩ := check_map_ordinals_l O Z g hb
  let a : FullMap M E := ⟨e,ei,ef⟩
  have ground d := (gval_check_map_l O Z g hb e ec d (e d)).mpr rfl
  obtain ⟨α,oa,eq⟩ := (eo κ).mp ok
  obtainₛ P,pair := ⟪{B,α}⟫
  obtainₛ A,packet := ⟪{P,ω}⟫
  obtain ⟨μ,V,reg,strong,rank,av⟩ := inaccessible_packet_rank C high (A:=A)
  have pv := v_transitive_l I rank A av P ((packet P).mpr (.inl rfl))
  have bv := v_transitive_l I rank P pv B ((pair B).mpr (.inl rfl))
  have αv := v_transitive_l I rank P pv α ((pair α).mpr (.inr rfl))
  have wv := v_transitive_l I rank A av ω ((packet ω).mpr (.inr rfl))
  have wμ := ZF.v_ordinal_height_l Z rank (hw.isOrdinal (ZF.modelsKP Z)) wv
  have aμ := ZF.v_ordinal_height_l Z rank oa αv
  obtain ⟨ν,νμ,sm⟩ := ZFC.inaccessible_member_small_l C hw wμ reg strong rank bv
  obtain ⟨regE,strongE⟩ := small_inaccessible_l C hw wμ sm νμ reg strong O g hb e ei ef ec
  have kμ : E.mem κ (e μ) := eq ▸ a.mem.mpr aμ
  have we := image_omega_kp_l e ei ef Z (ZF.modelsKP ZE) hw
  have inf : E.IsInfiniteCardinal J (e ω) (e μ) :=
    ⟨regE.isCardinal,ZF.exists_inclusionInjection ZE J (regE.isCardinal.1.transitive.memberSubset (a.mem.mpr wμ))⟩
  exact ⟨a,ground,α,μ,V,ν,eq,oa,aμ,wμ,νμ,sm,reg,strong,rank,bv,kμ,we,regE,strongE,inf,
    fun P space => ZF.fseq_bound_l J ZE we inf
      (ZF.exists_inclusionInjection ZE J (regE.isCardinal.1.transitive.memberSubset kμ)) space⟩

end Ordinary
section SeedBudget
variable {δ : M.Domain}
variable {N : Structure.{u}} {CN : N.Models ZFC}
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "J₀" => kp_pair_l (ZF.modelsKP ZN)

/-- Every object of the one copied limit rank, including higher-rank
names and their carrier codes, lies in the actual V_{j(δ)}. -/
theorem copied_packet_below_moved_rank {θ T : M.Domain} {j c : M.Domain → N.Domain}
    {s W π σ : N.Domain} (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (cut : CutCopy M N T j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ)
    (rank : V_d I θ T) (lim : M.IsLimitOrdinal θ) {Y : N.Domain}
    (moved : V_d J₀ (j δ) Y) {x : M.Domain} (xt : M.mem x T) : N.mem (c x) Y := by
  obtain ⟨α,A,αθ,rA,xA⟩ := (ZF.v_unfold_l I Z rank x).mp xt
  have aT := ZF.v_ordinal_mem_l I Z rank αθ
  have AT := ZF.v_mem_l I Z rA rank αθ
  have ca := cut.bound seed sc rank aT (v_ordinal_l I rA)
  have cA := cut.rank Z ZN rank lim aT AT rA
  exact (ZF.v_unfold_l J₀ ZN moved (c x)).mpr ⟨c α,c A,ca,cA,(cut.sub xt AT).mpr xA⟩

end SeedBudget

section ActualNames
variable {ω B R z : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z) (g : Generic_d M B R z G)
local_alias "E" => extension_l M Z B R z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
include O g

/-- The actual forcing, ground codes and names of the actual
post-forcing objects all fit the same inaccessible seed index.
Every collapse of this seed bounds μ below j(δ), covers all ground
subsets of the copied index, and puts the entire copied packet below
V_{j(δ)}. The same fine seed and constant-image witnesses can be supplied
to fine_seed_actual_shared_interval without choosing another seed. -/
theorem single_fine_seed_for_probe_names (high : UnboundedInaccessibles C)
    {δ μ A : M.Domain} (sc : UltimateL.Intro.SupercompactAt I δ)
    (hw : M.IsOmega ω) (oμ : M.IsOrdinal μ) {n : Nat} (v : Fin n → E.Domain)
    (e : FullMap M E) (ge : ∀ a, Gval_d M B R z G a (e.map a)) :
    ∃ (θ T : M.Domain) (τ : Fin n → M.Domain), M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧ V_d I θ T ∧
      M.mem μ T ∧ M.mem A T ∧ M.mem B T ∧ M.mem R T ∧ M.mem z T ∧ M.mem ω T ∧
      (∀ r, M.mem r A → M.mem r T) ∧
      (∀ i, M.mem (τ i) T ∧ Qval_d M B R z G (τ i) (v i)) ∧
      (∃ Y : E.Domain, V_d J (e.map θ) Y ∧ ∀ i, E.mem (v i) Y) ∧
      ∃ S U, ∃ h : FineNormal I δ T S U,
        let N := nu_structure_l I h.ultra.1 Z
        let CN := nu_models_zfc_l C h.ultra
        let ZN := ZFC.models_zf_l CN
        let J₀ := kp_pair_l (ZF.modelsKP ZN)
        ∃ (j : M.Domain → N.Domain) (s : N.Domain),
          ∃ _seed : UltimateL.CaptureModel.Seed C CN δ T j s,
          (∀ x, Nu_image_d I h.ultra.1 x (j x)) ∧
          (∀ {W π σ c}, (_cut : CutCopy M N T j s W π σ c) →
            N.mem (c μ) (j δ) ∧
            (∀ x, M.mem x T → ∀ Y, V_d J₀ (j δ) Y → N.mem (c x) Y) ∧
            ∀ x, M.mem x T → ∀ D, N.MemberSubset D (c x) → ∃ d, M.mem d T ∧ c d = D) := by
  obtain ⟨τ,value⟩ := Classical.axiomOfChoice (fun i : Fin n => by
    obtain ⟨t,_,out⟩ := value_name_l (v i)
    exact ⟨t,out⟩)
  let ps : Fin (n + 6) → M.Domain :=
    Fin.cases μ (Fin.cases A (Fin.cases B (Fin.cases R (Fin.cases z (Fin.cases ω τ)))))
  obtain ⟨P,_,read⟩ := ZF.finite_params_l I Z hw ps
  obtain ⟨θ,T,reg,strong,rank,pt⟩ := inaccessible_packet_rank C high (A:=P)
  have hit i := v_transitive_l I rank P pt (ps i) ((read _).mpr ⟨i,rfl⟩)
  have μT : M.mem μ T := hit 0
  have AT : M.mem A T := hit (Fin.succ 0)
  have BT : M.mem B T := hit (Fin.succ (Fin.succ 0))
  have RT : M.mem R T := hit (Fin.succ (Fin.succ (Fin.succ 0)))
  have zT : M.mem z T := hit (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))
  have wT : M.mem ω T := hit (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))
  have tT i : M.mem (τ i) T := hit i.succ.succ.succ.succ.succ.succ
  refine ⟨θ,T,τ,reg,strong,rank,μT,AT,BT,RT,zT,wT,v_transitive_l I rank A AT,
    fun i => ⟨tT i,value i⟩,?_,?_⟩
  · obtain ⟨b,hb⟩ := g.inhabited
    obtain ⟨k,kc,_,_⟩ := check_map_l O Z g hb
    have eq : k = e.map := funext fun a => (gval_check_map_l O Z g hb k kc a (e.map a)).mp (ge a)
    subst k
    have eo := image_ordinal_l e.map e.inj e.full Z.1 (internal_foundation_l O Z g) reg.isCardinal.1
    obtain ⟨Y,yr⟩ := ZF.v_exists_l J ZE eo
    exact ⟨Y,yr,fun i => name_value_rank_l Z rank O g hb e.map e.inj e.full kc yr (tT i) (value i)⟩
  · obtain ⟨S,U,h⟩ := supercompact_measure_exists C sc T
    obtain ⟨j,s,seed,images⟩ := FineSeedWithImages (C := C) h
    let W := ZFC.models_zf_l (nu_models_zfc_l C h.ultra)
    exact ⟨S,U,h,j,s,seed,images,fun cut => ⟨cut.bound seed sc rank μT oμ,
      fun x xt Y yr => copied_packet_below_moved_rank C seed cut sc rank reg.isLimitOrdinal yr xt,
      fun x xt D sub => cut.subset_copy Z W rank xt sub⟩⟩

end ActualNames

#print axioms copied_packet_below_moved_rank
#print axioms canonical_probe_budget_in_extension
#print axioms single_fine_seed_for_probe_names

end UltimateL.Intro.WeakCollapse
