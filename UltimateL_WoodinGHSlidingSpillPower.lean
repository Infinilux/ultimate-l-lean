import UltimateL_WoodinGHSlidingSpill
import UltimateL_WoodinGHSlidingClose
import UltimateL_WoodinGHPackPrevious
import UltimateL_WoodinGHHfStage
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
theorem gh_sliding_spill_power
    (tr : M.TransitiveSet S) (ll : M.IsLimitOrdinal i) (jl : Ja_d S i L)
    (au : M.mem A L) (bu : M.mem B L)
    (eq : ∀ z, M.mem z P ↔ M.mem z B ∧ M.MemberSubset z A) : M.mem P L := by
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ ghSlidingSubset_m (.bound 1) .newest
    delta0 := deltaₛ .atom _ _ _ }
  let ρ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  obtain ⟨G,gu,read⟩ := plain_jensen_limit_separation Z ll tr jl bu φ ρ (fun _ => au)
  have same : G = P := by
    apply Z.1.eq_of_same_members
    intro z
    rw [read,eq]
    simp only [φ,schema_read,ghSlidingSubset_sat_l]
    rfl
  exact same ▸ gu

include Z in
/-- The exact power of R in U is already a set in any proper limit
layer above the first omitted Wadge rank. -/
theorem gh_sliding_spill_real_power
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (zi : M.mem ζ i) (li : M.IsLimitOrdinal i) (jl : Ja_d S i L)
    (pow : GhSlidingPower (M:=M) R U P) : M.mem P L := by
  obtain ⟨Q,hq⟩ := ja_value_exists_l S P₀ ζ
  have jq : Ja_d S ζ Q := ⟨li.1.mem zi,hq⟩
  have agree := gh_sliding_spill_real_sets Z real idx xr hard jq
  obtain ⟨⟨_,_,_,_,seed,_⟩,_⟩ := hard
  have rs : M.mem R S := by
    obtain ⟨p,pr,tr,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  apply gh_sliding_spill_power Z seed.transitive li jl
    (ja_seed_l S P₀ jl.2 R rs) (ja_mem_l S P₀ zi hq jl.2)
  intro z
  rw [pow]
  exact ⟨fun h => ⟨(agree z h.2).mp h.1,h.2⟩,fun h => ⟨(agree z h.2).mpr h.1,h.2⟩⟩

include Z in
set_option maxHeartbeats 1600000 in
/-- Any subset of the ambient Vω in the model is available in Jζ.
The entire previous rank V_{ω+1} of a decoder is there as one object. -/
theorem gh_sliding_spill_previous
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (_dc : Dc_d J w) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (jq : Ja_d S ζ Q) (pu : M.mem P U) (rank : Vr_d U τ P)
    (suc : M.SuccessorOf τ w) :
    M.mem P Q ∧ ∀ V, V_d J w V → ∀ z, M.mem z P → M.MemberSubset z V := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have keep := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  -- Only an intermediate limit was used here, not general closure.
  obtain ⟨γ,gz,wg,lg⟩ := gh_sliding_hard_intermediate_limit Z real idx xr keep
  obtain ⟨C,hc⟩ := ja_value_exists_l S P₀ γ
  have jc : Ja_d S γ C := ⟨lg.1,hc⟩
  have cq := ja_mem_l S P₀ gz hc jq.2
  have cu := ja_mem_l S P₀ (lev.1.transitive ζ zb γ gz) hc lev.2
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have rc := ja_seed_l S P₀ hc R rs
  obtain ⟨W,wp,rw,eq⟩ := gh_pack_previous Z tu rud pu rank suc
  have wu := tu P pu W wp
  have sub V (rv : V_d J w V) z (zp : M.mem z P) : M.MemberSubset z V :=
    fun a az => rw.subset_l Z tu wu rv a ((eq z (tu P pu z zp)).mp zp a az)
  refine ⟨?_,sub⟩
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  have wq := gh_hf_powers Z real lz tr jq wz (ja_seed_l S P₀ jq.2 R rs) rv (rw.subset_l Z tu wu rv)
  apply gh_sliding_spill_power Z tr lz jq wq cq
  intro z
  constructor
  · intro zp
    exact ⟨gh_hf_powers Z real lg tr jc wg rc rv (sub V rv z zp),(eq z (tu P pu z zp)).mp zp⟩
  · rintro ⟨zc,sw⟩
    exact (eq z (tu C cu z zc)).mpr sw

#print axioms gh_sliding_spill_real_power
#print axioms gh_sliding_spill_previous
end UltimateL.Intro.RankMarker
