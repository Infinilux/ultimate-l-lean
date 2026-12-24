import UltimateL_WoodinGHInfinitaryTree
import UltimateL_WoodinGHUnionProjectionUp
import UltimateL_WoodinGHTraceHeight
import UltimateL_WoodinGHOrdinalGamePullback
import UltimateL_WoodinGHUBLeftScaleSource

/-! The same outer AD model supplies codes for every inner payoff.
Only the ordinal-game conclusion uses a game-determinacy hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

def GhOuterSuslinCover (w R : N.Domain) : Prop :=
  ∀ B, N.MemberSubset B R → ∃ α Q F T, M.IsOrdinal α ∧
    M.IsCartesianProduct I Q (e.map w) α ∧ Fseq_space_d I (e.map w) Q F ∧
    Tree_d (M:=M) F T ∧ ∀ x, Tp_projection_d I (e.map w) (e.map w) Q F T x ↔ M.mem x (e.map B)

include W in
/-- Taking the complement in the smaller model gives the second tree
in the overmodel. This does not give an SCS representation inside N. -/
theorem gh_outer_cover_two {w R : N.Domain} (cover : GhOuterSuslinCover Z e w R) :
    ∀ B, N.MemberSubset B R → GhTwoSuslin Z (e.map w) (e.map R) (e.map B) := by
  intro B br
  obtainₛ A,ca := ⟪x ∈ R | ¬ x ∈ B⟫
  obtain ⟨α,Q,F,T,oa,pa,fa,ta,read⟩ := cover B br
  obtain ⟨β,Q',F',T',ob,pb,fb,tb,read'⟩ := cover A (fun x xa => ((ca x).mp xa).1)
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr br,e.map A,α,β,?_,oa,
    ⟨Q,F,T,pa,fa,ta,fun x _ => read x⟩,ob,⟨Q',F',T',pb,fb,tb,fun x _ => read' x⟩⟩
  intro y
  constructor
  · intro ya
    obtain ⟨x,xa,rfl⟩ := (e.full A y).mp ya
    obtain ⟨xr,xb⟩ := (ca x).mp xa
    exact ⟨e.mem.mpr xr,fun h => xb (e.mem.mp h)⟩
  · rintro ⟨yr,yb⟩
    obtain ⟨x,xr,rfl⟩ := (e.full R y).mp yr
    exact e.mem.mpr ((ca x).mpr ⟨xr,fun h => yb (e.mem.mpr h)⟩)

theorem gh_cover_local_infinity_borel {w R : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (real : Baire_d I (e.map w) (e.map R))
    (ad : AD_d I) (cover : GhOuterSuslinCover Z e w R) :
    ∀ B, N.MemberSubset B R → GhLocalInfinityBorel W R B := by
  intro B br
  obtain ⟨_,_,_,_,op,prod,fs,tree,proj⟩ := cover B br
  exact gh_local_infinity_borel_of_suslin Z W e inner nr real ad br op prod fs tree proj

variable (C : M.Models ZFC)
local_alias "V" => ZFC.models_zf_l C

/-- The game input is confined to the actual large trace model. -/
def GhTraceGames {Γ R T : M.Domain} (big : Seed (M:=M) Γ R T) : Prop :=
  let D := relativeModel V T
  let WD := la_model_zf_l T V big.transitive
  let P := kp_pair_l (ZF.modelsKP WD)
  ∀ v θ : D.Domain, Baire_d P v (big.real V) → Theta P (big.real V) θ →
    GhOrdinalSCSGames WD v (big.real V) θ

/-- Build the common embedding without assuming any scales. A scale
for an individual small-model payoff suffices for its own projection. -/
theorem gh_trace_pointwise_cover {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let L := relativeModel V S
    let WL := la_model_zf_l S V small.transitive
    let D := relativeModel V T
    let WD := la_model_zf_l T V big.transitive
    let P := kp_pair_l (ZF.modelsKP WD)
    ∃ m : FullMap L D, Im_d m.map ∧ m.map (small.real V) = big.real V ∧ AD_d P ∧
      ∃ v, Baire_d (kp_pair_l (ZF.modelsKP WL)) v (small.real V) ∧
        Baire_d P (m.map v) (m.map (small.real V)) ∧
        ∀ B, L.MemberSubset B (small.real V) → UniversalBaire (M:=M) w R B.val ∧
          (GhIndividuallyUBScale C w R B.val → ∃ α Q F U, D.IsOrdinal α ∧
            D.IsCartesianProduct P Q (m.map v) α ∧ Fseq_space_d P (m.map v) Q F ∧
            Tree_d F U ∧ ∀ x, Tp_projection_d P (m.map v) (m.map v) Q F U x ↔ D.mem x (m.map B)) := by
  intro L WL D WD J'
  have had := Wadge.trace_ad C count pc real top tr big
  have trace := tr
  obtain ⟨p,T',pr,tc,law⟩ := tr
  have seed' : Seed (M:=M) Γ R T' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  have eqT := big.unique V seed'
  have memA : La_d T A := eqT.symm ▸ ((law A).mp ((top A).mpr ⟨sub,ub⟩)).2
  obtain ⟨m,same⟩ := Wadge.common_map V small big memA
  have eq : m.map (small.real V) = big.real V := Subtype.ext (same _)
  have ad := (ad_axiom_sat_l (ZF.modelsKP WD)).mp had
  have inner : Im_d m.map := by
    refine ⟨m.inj,m.full,?_⟩
    intro a oa
    have j := la_inner_l V big.transitive
    have ao : M.IsOrdinal a.val := (KP.kp_ord_image_l (ZF.modelsKP WD) (ZF.modelsKP V)
      Subtype.val j.inj j.full).mp oa
    exact ⟨⟨a.val,la_ordinal_l S (ZF.models_kpi_l V) small.transitive ao⟩,Subtype.ext (same _)⟩
  have j := la_inner_l V big.transitive
  obtain ⟨u,real'⟩ := Wadge.reflect_reals V WD j (r:=big.real V) real
  have hi : Baire_d J' u (m.map (small.real V)) := eq.symm ▸ real'
  obtain ⟨v,nr⟩ := Wadge.reflect_reals WD WL inner (r:=small.real V) hi
  obtain rfl : u = m.map v := hi.1.eq_l WD.1 (image_omega_kp_l m.map m.inj m.full WL (ZF.modelsKP WD) nr.1)
  refine ⟨m,inner,eq,ad,v,nr,hi,?_⟩
  intro B br
  have er : D.MemberSubset (m.map B) (big.real V) := eq ▸ ((image_subset_iff_l m.map m.inj m.full).mpr br)
  have sr : M.MemberSubset (m.map B).val R := (image_subset_iff_l _ j.inj j.full).mpr er
  have hit : La_d T' (m.map B).val := eqT ▸ (m.map B).property
  have uB := ((top _).mp ((law _).mpr ⟨sr,hit⟩)).2
  rw [same B] at uB
  refine ⟨uB,?_⟩
  intro sc
  rw [← same B] at sc
  obtain ⟨u',α,Q,F,U,rb,op,prod,fs,tree,proj⟩ :=
    gh_trace_suslin_of_ub_scale C real top trace big (m.map B) er sc
  obtain rfl : u' = m.map v := rb.1.eq_l WD.1 hi.1
  exact ⟨α,Q,F,U,op,prod,fs,tree,proj⟩

set_option maxHeartbeats 2000000 in
/-- The infinity-Borel conclusion has no game premise. For the ordinal
clause the outer strategies can be pulled back to the small model. -/
theorem gh_trace_within_scales {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T)
    (source : ∀ B, La_d S B → M.MemberSubset B R → UniversalBaire (M:=M) w R B →
      GhIndividuallyUBScale C w R B) :
    let L := relativeModel V S
    let WL := la_model_zf_l S V small.transitive
    let P := kp_pair_l (ZF.modelsKP WL)
    AD_d P ∧ (∀ B, L.MemberSubset B (small.real V) → GhLocalInfinityBorel WL (small.real V) B) ∧
      ∃ v θ, Baire_d P v (small.real V) ∧ Theta P (small.real V) θ ∧ Dc_d P v ∧
        (GhTraceGames C big → GhOrdinalDeterminacy WL v (small.real V) θ) := by
  intro L WL P
  let D := relativeModel V T
  let WD := la_model_zf_l T V big.transitive
  let J' := kp_pair_l (ZF.modelsKP WD)
  obtain ⟨m,inner,eq,ad,v,nr,hi,sus⟩ :=
    gh_trace_pointwise_cover C count pc real top tr sub ub small big
  have real' : Baire_d J' (m.map v) (big.real V) := eq ▸ hi
  have cover : GhOuterSuslinCover WD m v (small.real V) := by
    intro B br
    have j := la_inner_l V small.transitive
    have sr : M.MemberSubset B.val R := (image_subset_iff_l _ j.inj j.full).mpr br
    exact (sus B br).2 (source B.val B.property sr (sus B br).1)
  obtain ⟨θ,th⟩ := theta_exists WL (small.real V)
  refine ⟨gh_union_ad_down WD WL m nr hi inner ad,gh_cover_local_infinity_borel WD WL m inner nr hi ad cover,
    v,θ,nr,th,gh_relative_dc C real sub small v nr.1,?_⟩
  intro games
  obtain ⟨τ,ot⟩ := theta_exists WD (big.real V)
  have play := games _ τ real' ot
  rw [← eq] at ot play
  exact gh_ordinal_determinacy_of_outer_scs WD WL m nr hi ad th ot (gh_outer_cover_two WD WL m cover) play

#print axioms gh_trace_within_scales
end UltimateL.Intro.RankMarker
