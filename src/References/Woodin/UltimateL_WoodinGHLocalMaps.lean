import UltimateL_WoodinGHPoolDerivation

/-! The input need not be OD. The finite output uses only rows
indexed by prefixes of the current word. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q H κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q H κ F p s f)


include Z in
theorem gh_plain_table {k : Nat} (φ : BinarySchema k) {A : M.Domain} (ρ : Env M k)
    (R : M.Domain → M.Domain → Prop) (sat : ∀ x y, φ.denote ρ x y ↔ R x y)
    (total : ∀ x, M.mem x A → ∃ y, R x y)
    (unique : ∀ x, M.mem x A → ∀ y z, R x y → R x z → y = z) :
    ∃ B F, Fn0_d A B F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x A ∧ R x y := by
  have all x (xa : M.mem x A) : ∃ y, φ.denote ρ x y := by
    obtain ⟨y,h⟩ := total x xa
    exact ⟨y,(sat x y).mpr h⟩
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ A all
  have same x xa y z (h : φ.denote ρ x y) (k : φ.denote ρ x z) :=
    unique x xa y z ((sat x y).mp h) ((sat x z).mp k)
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ all same (target := B) (by
    intro x y xa h
    obtain ⟨z,hz,k⟩ := collect x xa
    exact (same x xa y z h k).symm ▸ hz)
  refine ⟨B,F,fn0_of_function_l K ff,fun x y => (read x y).trans (and_congr_right fun _ => sat x y)⟩
include hw wk index tab alpha in
theorem gh_plain_maps {T : M.Domain} :
    ∃ B D, Fn0_d I B D ∧
      ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q T κ F p s f := by
  let φ : BinarySchema 7 := ⟨closedₛ ghMapOf_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,P,Q,T,κ,F,p].get i,fun _ => ω⟩
  have sat s f : φ.denote ρ s f ↔ GhMapOf ω P Q T κ F p s f := by
    simp only [φ,schema_read,ghMapOf_sat_l Z]
    rfl
  refine gh_plain_table Z φ ρ _ sat ?_ ?_
  · intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    have ow := hw.isOrdinal K
    obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ s (ow.transitive n nw)
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J n p
    obtain ⟨f,_,enc⟩ := gh_encoder Z wk index tab alpha (fn0_of_function_l K sf)
      (ow.transitive n nw) (ow.mem nw) h.2.2 ((rq_words_l Z).mpr ys)
    exact ⟨f,n,nw,fn0_of_function_l K sf,A,R,X,h,enc⟩
  · rintro s _ f g m ⟨_,_,sf,_,_,_,h,enc⟩
    exact gh_stage_map Z h sf m enc

set_predicate GhFlipRow / ghFlipRow_m (ω P Q H κ F p s U) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, ∃ X f Y, Fn0_d(n,ω,s) ∧ GhSourceOf(ω,P,Q,H,κ,s,X) ∧
    GhMapOf(ω,P,Q,H,κ,F,p,s,f) ∧ Rq_words_d(n,p,Y) ∧ GhClubImage(κ,X,Y,f,U)⟫

include sources maps in
theorem gh_local_read {s U : M.Domain} (si : M.mem s I) :
    GhClubRow (M := M) ω κ p L D s U ↔ GhFlipRow (M := M) ω P Q H κ F p s U := by
  constructor
  · rintro ⟨n,nw,X,f,Y,sf,sx,sm,w,g⟩
    exact ⟨n,nw,X,f,Y,sf,((sources s X).mp sx).2,((maps s f).mp sm).2,w,g⟩
  · rintro ⟨n,nw,X,f,Y,sf,sx,sm,w,g⟩
    exact ⟨n,nw,X,f,Y,sf,(sources s X).mpr ⟨si,sx⟩,(maps s f).mpr ⟨si,sm⟩,w,g⟩

theorem gh_local_congr {s U G : M.Domain}
    (agree : ∀ v V, M.MemberSubset v s → (Rd_entry_d v V F ↔ Rd_entry_d v V G))
    : GhFlipRow (M := M) ω P Q H κ F p s U ↔
    GhFlipRow (M := M) ω P Q H κ G p s U := by
  unfold GhFlipRow
  refine exists_congr fun n => and_congr_right fun _ => exists_congr fun X =>
    exists_congr fun f => exists_congr fun Y => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  unfold GhMapOf
  refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun A => exists_congr fun R => exists_congr fun B => and_congr_right fun _ => ?_
  unfold GhEncoder
  apply forall_congr'
  intro d
  apply iff_congr Iff.rfl
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  unfold GhEncoding
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun y =>
    iff_congr Iff.rfl (and_congr_right fun _ => ?_)
  unfold GhDigit
  exact exists_congr fun v => exists_congr fun V => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun vs => and_congr (agree v V vs) Iff.rfl

#print axioms gh_plain_table
#print axioms gh_plain_maps
#print axioms gh_local_read
#print axioms gh_local_congr
end UltimateL.Intro.RankMarker
