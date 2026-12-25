import UltimateL_WoodinGHSlidingSpillHf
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


set_predicate GhSpillDomain / ghSpillDomain_m (G Y r) in M :=
  ⟪∃ z ∈ Y, rd_entry0_sat_l(r,z,G)⟫

set_predicate GhSpillRange / ghSpillRange_m (G B z) in M :=
  ⟪∃ r ∈ B, rd_entry0_sat_l(r,z,G)⟫

include Z in
set_option maxHeartbeats 1250000 in
/-- A small single-valued real chart suffices to transfer all
U-subsets of its target. No choice function in the lower layer. -/
theorem gh_sliding_spill_quotient
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (lz : M.IsLimitOrdinal ζ) (jq : Ja_d S ζ Q) (zb : M.mem ζ β)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B Q))
    (rq : M.mem R Q) (pq : M.mem P Q) (gq : M.mem G Q)
    (onto : ∀ y, M.mem y P → ∃ r, M.mem r R ∧ Rd_entry_d r y G)
    (single : ∀ r u v, Rd_entry_d r u G → Rd_entry_d r v G → u=v)
    (yu : M.mem Y U) (yp : M.MemberSubset Y P) : M.mem Y Q := by
  have qu := ja_mono_l S P₀ (lev.1.transitive ζ zb) jq.2 lev.2
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghSpillDomain_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨fun i => [G,Y].get i,fun _ => G⟩
  obtain ⟨B,bu,read⟩ := plain_jensen_limit_separation Z lim tr lev (qu R rq) φ ρ
    (Fin.cases (qu G gq) (Fin.cases yu (fun i => i.elim0)))
  have dom r : M.mem r B ↔ M.mem r R ∧ GhSpillDomain G Y r := by
    rw [read]
    simp only [φ,schema_eval,ghSpillDomain_sat_l Z.1]
    rfl
  have bq := (agree B (fun r rb => ((dom r).mp rb).1)).mp bu
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghSpillRange_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨fun i => [G,B].get i,fun _ => G⟩
  obtain ⟨D,dq,row⟩ := plain_jensen_limit_separation Z lz tr jq pq ψ η
    (Fin.cases gq (Fin.cases bq (fun i => i.elim0)))
  have ran z : M.mem z D ↔ M.mem z P ∧ GhSpillRange G B z := by
    rw [row]
    simp only [ψ,schema_eval,ghSpillRange_sat_l Z.1]
    rfl
  have eq : D=Y := by
    apply Z.1.eq_of_same_members
    intro z
    rw [ran]
    constructor
    · rintro ⟨_,r,rb,rz⟩
      obtain ⟨_,y,hy,ry⟩ := (dom r).mp rb
      exact single r y z ry rz ▸ hy
    · intro zy
      obtain ⟨r,rr,rz⟩ := onto z (yp z zy)
      exact ⟨yp z zy,r,(dom r).mpr ⟨rr,z,zy,rz⟩,rz⟩
  exact eq ▸ dq

include Z in
set_option maxHeartbeats 1700000 in
/-- At rank ω+2, all objects of the decoded space lie in the
original Jζ. The entire space itself, as an actual set, belongs to
*every* limit Jensen layer above ζ, without assuming those layers ready. -/
theorem gh_sliding_spill_rank
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (xu : M.mem X U) (rank : Vr_d U α X)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (jq : Ja_d S ζ Q) :
    M.MemberSubset X Q ∧
      ∀ i L, M.mem ζ i → M.IsLimitOrdinal i → Ja_d S i L → M.mem X L := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have keep := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have rq := ja_seed_l S P₀ jq.2 R rs
  obtain ⟨P,px,rt,eq⟩ := gh_pack_previous Z tu rud xu rank st
  obtain ⟨pq,sub⟩ := gh_sliding_spill_previous Z real idx dc xr keep jq (tu X xu P px) rt sw
  obtain ⟨G,gq,onto,single⟩ := gh_sliding_spill_hf Z real lz wz tr jq rq pq sub
  have agree := gh_sliding_spill_real_sets Z real idx xr keep jq
  have xq : M.MemberSubset X Q := by
    intro Y yx
    have yu := tu X xu Y yx
    exact gh_sliding_spill_quotient Z tr lim lev lz jq zb agree rq pq gq onto single yu
      ((eq Y yu).mp yx)
  refine ⟨xq,?_⟩
  intro i L zi li jl
  have ql := ja_mem_l S P₀ zi jq.2 jl.2
  apply gh_sliding_spill_power Z tr li jl ((ja_transitive_l S P₀ tr jl.2) Q ql P pq) ql
  intro z
  exact ⟨fun zx => ⟨xq z zx,(eq z (tu X xu z zx)).mp zx⟩,fun h =>
    (eq z (tu Q (ja_mem_l S P₀ zb jq.2 lev.2) z h.1)).mpr h.2⟩

#print axioms gh_sliding_spill_quotient
#print axioms gh_sliding_spill_rank
end UltimateL.Intro.RankMarker
