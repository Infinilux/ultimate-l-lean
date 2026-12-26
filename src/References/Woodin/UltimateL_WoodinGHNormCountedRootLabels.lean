import UltimateL_WoodinGHNormCountedRootCore
import UltimateL_WoodinGHCutDecodeRead
import UltimateL_WoodinGHTinyHit

/-! Intrinsic countable ordinal labels for the original native root. The
label is minimized over *all* countable ready carriers covering the given
unordered support. Thus neither a numbering nor a choice of carrier is part
of the label. Agreement below is for the same distinguished real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R σ τ x B q p Ω : M.Domain}
set_option maxHeartbeats 2200000

set_predicate GhNormCoreCarrier / ghNormCoreCarrier_m (w σ B) in M using J :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∧
    rd_closed_sat_l(B) ∧ w ∈ B ∧ σ ⊆ B ∧
    ∃ s ∈ B, binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] ,s,B,s)⟫

set_predicate GhNormCoreLabelHit / ghNormCoreLabelHit_m (w σ x q) in M using Z, J :=
  ⟪KP.ord0_sat_l(q) ∧ ∃ B, GhNormCoreCarrier(w,σ,B) ∧ GhCutDecodes(B,q,x)⟫

set_predicate GhNormCoreLabel / ghNormCoreLabel_m (w σ x q) in M using Z, J :=
  ⟪GhNormCoreLabelHit(w,σ,x,q) ∧ ∀ i ∈ q, ¬GhNormCoreLabelHit(w,σ,x,i)⟫

theorem gh_norm_core_label_unique (one : GhNormCoreLabel Z w σ x p)
    (two : GhNormCoreLabel Z w σ x q) : p=q := by
  rcases KP.ordinal_trichotomy_l K one.1.1 two.1.1 with eq|lt|gt
  · exact eq
  · exact (two.2 p lt one.1).elim
  · exact (one.2 q gt two.1).elim

theorem gh_norm_core_label_monotone (st : M.MemberSubset σ τ)
    (one : GhNormCoreLabel Z w σ x p) (two : GhNormCoreLabel Z w τ x q) :
    M.MemberSubset p q := by
  rcases KP.ordinal_trichotomy_l K one.1.1 two.1.1 with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact two.1.1.transitive.memberSubset lt
  obtain ⟨_,B,⟨tr,sm,rud,wb,tb,s⟩,rd⟩ := two.1
  exact (one.2 q gt ⟨two.1.1,B,⟨tr,sm,rud,wb,fun v vs => tb v (st v vs),s⟩,rd⟩).elim

theorem gh_norm_core_label_exists {f g E : M.Domain} (real : Baire_d J w R)
    (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R)
    (sr : M.MemberSubset σ R) (small : M.CardinalLessOrEqual J σ w) :
    ∃ q, GhNormCoreLabel Z w σ x q := by
  obtain ⟨_,_,B,_,s,_,p,emb,sup,_,wa,tr,sm,rud,⟨sb,ready⟩,_,_,hit,tape⟩ :=
    gh_norm_counted_root_collapse Z real dc idx xr er goal sr small
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pq,_⟩ := tape
  have op := (oc_pair_types_l J Z (gh_pair_cert_ambient Z pq)).2.2
  have first : GhNormCoreLabelHit Z w σ x p := ⟨op,B,
    ⟨tr,sm,rud,emb.2.2.1 w wa,fun v vs => emb.2.2.1 v (sup v vs),
      s,sb,(gh_club_test Z tr sb).mpr ready⟩,(gh_cut_decodes tr).mpr hit⟩
  let φ : UnarySchema 3 := ⟨closedₛ ghNormCoreLabelHit_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,σ,x].get i,fun _=>x⟩
  have law i : φ.denote ρ i ↔ GhNormCoreLabelHit Z w σ x i := by
    simp only [φ,schema_eval]
    apply ghNormCoreLabelHit_sat_l <;> first | exact Z | exact K | exact J | exact Z.1
  obtain ⟨q,_,yes,least⟩ := ZF.ordinal_min_l Z φ ρ op ((law p).mpr first)
  exact ⟨q,(law q).mp yes,fun i iq h=>least i iq ((law i).mpr h)⟩

/-- All real- and set-queries at that tag in each attaining carrier agree.
The carrier really is a Jensen limit, and q is below the model's ω₁. -/
theorem gh_norm_core_label_read (hw : M.IsOmega w) (hart : M.IsHartogsNumber J Ω w)
    (label : GhNormCoreLabel Z w σ x q) :
    M.mem q Ω ∧
    (∃ B, GhNormCoreCarrier Z w σ B ∧ GhCutDecodes (M:=M) B q x) ∧
    ∀ B, GhNormCoreCarrier Z w σ B → GhCutDecodes (M:=M) B q x →
      (∃s γ, M.IsLimitOrdinal γ ∧ Ja_d (M:=M) s γ B) ∧
      GhRootTape Z B w q x ∧ ∀ y, GhFixedHit (M:=M) B q y ↔ y=x := by
  obtain ⟨B,carrier,read⟩ := label.1.2
  have h := (gh_cut_decodes carrier.1).mp read
  have sub := carrier.1 q h.choose
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J sub
  obtain ⟨_,ib⟩ := carrier.2.1
  refine ⟨(hart.2 q label.1.1).mpr (ZF.exists_compositionInjection Z J incl ib),
    ⟨B,carrier,read⟩,?_⟩
  rintro T ⟨tr,_,rud,wt,_,s,st,ready⟩ dec
  have hit := (gh_cut_decodes tr).mp dec
  obtain ⟨γ,lim,stage,_,_⟩ := gh_ready_limit Z tr st ((gh_club_test Z tr st).mp ready)
  exact ⟨⟨s,γ,lim,stage⟩,(gh_root_tape_read Z tr rud hw wt).mp hit,
    fun y => ⟨fun yes=>gh_fixed_hit_unique Z hw tr rud wt yes hit,fun eq=>eq ▸ hit⟩⟩

#print axioms gh_norm_core_label_unique
#print axioms gh_norm_core_label_monotone
#print axioms gh_norm_core_label_exists
#print axioms gh_norm_core_label_read
end UltimateL.Intro.RankMarker
