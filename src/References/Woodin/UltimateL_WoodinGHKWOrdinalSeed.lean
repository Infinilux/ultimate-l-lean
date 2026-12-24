import UltimateL_WoodinGHRelativePacketRead
import UltimateL_WoodinGHShortCutFamily

/-! An ordinal-set parameter for the *same* original principal trace model.
The generator is reconstructed in L(Y,R) by an absolute packet read; it is
not assumed hereditarily definable from itself. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate GhKWDecoded / ghKWDecoded_m (Y R A) in M using Z :=
  ⟪∀ x, x∈A ↔ x∈R ∧ GhPacketLaRead(Y,x)⟫

include Z in
theorem gh_kw_decoded_in_seed {Y R A S : M.Domain} (rd : GhKWDecoded Y R A)
    (s : Seed (M:=M) Y R S) : La_d S A := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  let im := la_inner_l Z s.transitive
  let e : FullMap L M := ⟨Subtype.val,im.inj,im.full⟩
  let y : L.Domain := ⟨Y,s.contains_left Z⟩
  let r : L.Domain := ⟨R,s.contains_right Z⟩
  let φ : UnarySchema 1 := ⟨closedₛ ghPacketLaRead_m (.bound 1) .newest⟩
  let ρ : Env L 1 := ⟨fun _ => y,fun _ => y⟩
  have reads (x : L.Domain) : φ.denote ρ x ↔ GhPacketLaRead (M:=M) Y x.val := by
    have h : φ.denote ρ x ↔ GhPacketLaRead (M:=L) y x := by
      simp only [φ,schema_eval,ghPacketLaRead_sat_l W]
      rfl
    exact h.trans (gh_packet_la_read_absolute Z W e im.ord)
  obtain ⟨B,sep⟩ := ZF.separation_exists_d W φ ρ r
  have eq : B.val=A := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xb
      obtain ⟨v,vb,rfl⟩ := (e.full B x).mp xb
      obtain ⟨vr,hit⟩ := (sep v).mp vb
      exact (rd _).mpr ⟨vr,(reads v).mp hit⟩
    · intro xa
      obtain ⟨xr,hit⟩ := (rd x).mp xa
      obtain ⟨v,vr,rfl⟩ := (e.full r x).mp xr
      exact e.mem.mpr ((sep v).mpr ⟨vr,(reads v).mpr hit⟩)
  exact eq ▸ B.property

theorem gh_kw_ordinal_seed {R A S θ : M.Domain} (sub : M.MemberSubset A R)
    (s : Seed (M:=M) A R S) (all : ∀ z, La_d S z) (code : GhBoundedInfinityBorel Z R θ A) :
    ∃ τ Y T, M.mem τ θ ∧ M.IsOrdinal τ ∧ M.MemberSubset Y τ ∧ GhKWDecoded Y R A ∧
      Seed (M:=M) Y R T ∧ ∀ z, La_d T z := by
  obtain ⟨τ,Y,tt,ot,ys,read,_⟩ := code
  have law : GhKWDecoded Y R A := by
    intro x
    obtain ⟨L,b⟩ := seed_exists Z Y x
    exact ⟨fun xa => ⟨sub x xa,(gh_packet_la_read_exact Z b).mpr ((read x (sub x xa) L b).mp xa)⟩,
      fun ⟨xr,hit⟩ => (read x xr L b).mpr ((gh_packet_la_read_exact Z b).mp hit)⟩
  obtain ⟨T,t⟩ := seed_exists Z Y R
  exact ⟨τ,Y,T,tt,ot,ys,law,t,fun x => gh_real_seed_monotone_param Z t
    (gh_kw_decoded_in_seed Z law t) s (all x)⟩

/-- For the original designated UB generator itself, not just for some
real set or for a model with the same reals. -/
theorem gh_kw_traced_ordinal_seed {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : LargeCardinal.Wd_proper_d (pairs C)) (tr : V.SatisfiesSentence traceSentence)
    {w R A S : V.Domain} (real : Baire_d (pairs C) w R) (sub : V.MemberSubset A R)
    (ub : UniversalBaire (M:=V) w R A) (seed : Seed (M:=V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let W := la_model_zf_l S D seed.transitive
    let r := seed.real D
    let a : L.Domain := ⟨A,seed.contains_left D⟩
    ∀ θ : L.Domain, Theta (kp_pair_l (ZF.modelsKP W)) r θ → ∃ τ Y T : L.Domain,
      L.mem τ θ ∧ L.IsOrdinal τ ∧ L.MemberSubset Y τ ∧ GhKWDecoded Y r a ∧
      Seed (M:=L) Y r T ∧ ∀ z, La_d T z := by
  intro D L W r a θ th
  obtain ⟨s,ss⟩ := seed_exists W a r
  have all : ∀ x : L.Domain, La_d s x := by
    have eq : s.val=S := (ss.image D W (la_inner_l D seed.transitive)).unique D seed
    have same : s=(⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eq
    rw [same]
    exact la_model_all_l D seed.transitive
  have ar : L.MemberSubset a r := fun x h => sub x.val h
  exact gh_kw_ordinal_seed W ar ss all
    (gh_traced_bounded_infinity_borel_checked V C count pc tr real sub ub seed θ th a ar)

#print axioms gh_kw_decoded_in_seed
#print axioms gh_kw_ordinal_seed
#print axioms gh_kw_traced_ordinal_seed
end UltimateL.Intro.RankMarker
