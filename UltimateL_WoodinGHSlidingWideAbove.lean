import UltimateL_WoodinGHSlidingWideBlocks
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 2100000 in
/-- Internal ordinal addition stays below a genuine Ready height.
For fixed a<β the ordinal part of J_{i+1}(a) is strictly increasing,
strictly above a, and still below β. A minimal counterexample argument
in the model compares that function to i ↦ a+i. -/
theorem gh_sliding_ready_add
    (tr : M.TransitiveSet S) (lev : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su)
    (ab : M.mem a β) (ib : M.mem i β) (sum : M.IsOrdinalAddition J b a i) :
    M.mem b β := by
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have oa := lim.1.mem ab
  have ta := oa.transitive
  have rise j (jb : M.mem j β) :=
    gh_nested_height_ready Z ta lim lev tu ht cross ((ht a).mp ab).1 jb
  obtainₛ D,cut := ⟪j ∈ β | ∃ h ∈ β, ∃ s,
    GhNestedHeight(a,j,h) ∧ ordAdd(s,a,j) ∧ h ∈ s⟫ using J
  have none j (jd : M.mem j D) : False := by
    obtain ⟨k,kd,first⟩ := KP.mem_minimal_exists_d K ⟨j,jd⟩
    obtain ⟨kb,h,hb,s,fh,add,hs⟩ := (cut k).mp kd
    have ok := lim.1.mem kb
    have ah := gh_nested_height_base Z ta oa (fun _ => id) ok fh
    rcases (ZF.ordinalAddition_mem_iff Z J ok add).mp hs with ha|⟨l,lk,hl⟩
    · exact KP.mem_irrefl_d K a (oa.transitive h ha a ah)
    have lb := lim.1.transitive k kb l lk
    obtain ⟨c,cb,fc⟩ := rise l lb
    exact first l ((cut l).mpr ⟨lb,c,cb,h,fc,hl,
      gh_nested_height_strict Z ta ok lk fc fh⟩) lk
  obtain ⟨h,hb,fh⟩ := rise i ib
  have ob := ZF.ordinalAddition_isOrdinal Z J oa (lim.1.mem ib) sum
  rcases KP.ordinal_trichotomy_l K ob (lim.1.mem hb) with rfl|lt|gt
  · exact hb
  · exact lim.1.transitive h hb b lt
  exact (none i ((cut i).mpr ⟨ib,h,hb,b,fh,sum,gt⟩)).elim

include Z in
set_option maxHeartbeats 1750000 in
/-- The finite multipliers are the original model's naturals.
At the omega product the guaranteed conclusion is inclusion, not membership. -/
theorem gh_sliding_ready_product
    (hw : M.IsOmega w) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (wz : M.mem w ζ) (zb : M.mem ζ β)
    (mul : M.IsOrdinalMultiplication J a ζ w) : M.MemberSubset a β := by
  have oz := lev.1.mem zb
  have ow := hw.isOrdinal K
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtainₛ D,cut := ⟪n ∈ w | ∃ s, ordMul(s,ζ,n) ∧ ¬ s ∈ β⟫ using J
  have ok n (nw : M.mem n w) s (sn : M.IsOrdinalMultiplication J s ζ n) : M.mem s β := by
    apply Classical.byContradiction
    intro no
    obtain ⟨k,kd,first⟩ := KP.mem_minimal_exists_d K ⟨n,(cut n).mpr ⟨nw,s,sn,no⟩⟩
    obtain ⟨kw,t,kt,nt⟩ := (cut k).mp kd
    apply nt
    rcases Internal.omega_cases_l K hw kw with zero|⟨j,jw,succ⟩
    · have zt := (ZF.ordinalMultiplication_zero_iff Z J oz zero).mp kt
      have eq := Z.1.eq_of_empty_l zt empty
      exact eq.symm ▸ lev.1.transitive ζ zb e (oz.transitive w wz e ew)
    obtain ⟨u,ju,add⟩ := (ZF.ordinalMultiplication_successor_iff Z J oz (ow.mem jw) succ).mp kt
    have ub : M.mem u β := Classical.byContradiction fun bad =>
      first j ((cut j).mpr ⟨jw,u,ju,bad⟩) succ.predecessor_mem
    exact gh_sliding_ready_add Z tr lev su ready ub zb add
  intro d da
  obtain ⟨k,kw,s,sm,i,iz,add⟩ := (ZF.ordinalMultiplication_mem_iff Z J oz ow mul).mp da
  exact gh_sliding_ready_add Z tr lev su ready (ok k kw s sm) (lev.1.transitive ζ zb i iz) add

include Z in
/-- Strict high-rank endpoint. No assumption that the omega-fold product
is in the carrier: this membership is the conclusion. -/
theorem gh_sliding_wide_above
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X L)
    (wτ : M.mem w τ) (τξ : M.mem τ ξ) (ξα : M.mem ξ α)
    (mul : M.IsOrdinalMultiplication J a ζ w) : M.mem a β := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have hard' := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := hard'
  have sub := gh_sliding_ready_product Z real.1 seed.transitive lev su ready wz zb mul
  have oa := ZF.ordinalMultiplication_isOrdinal Z J (lev.1.mem zb) (real.1.isOrdinal K) mul
  rcases KP.ordinal_trichotomy_l K oa lev.1 with rfl|lt|gt
  · exact (gh_sliding_wide_blocks Z real idx xr hard frame wτ τξ ξα mul).elim
  · exact lt
  exact (KP.mem_irrefl_d K β (sub β gt)).elim

#print axioms gh_sliding_ready_add
#print axioms gh_sliding_ready_product
#print axioms gh_sliding_wide_above
end UltimateL.Intro.RankMarker
