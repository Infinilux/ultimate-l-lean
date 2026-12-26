import UltimateL_WoodinGHWitnessVote

/-! The level and ordinal code can both vary. An index may
offer several such tests. Use the original decoder throughout. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {P L a t H r : M.Domain} (ultra : Maximal_d (ℳ:=M) D V)
    (cc : FilterZF.Cc_d w D V) (xr : M.mem x R)

def GhAllowedHit (P a T q : M.Domain) : Prop :=
  ∃ l, Rd_entry_d a l P ∧ KPair_d M l T q

def GhRealAnswer (R P a y : M.Domain) : Prop :=
  M.mem y R ∧ ∃ T q, GhAllowedHit (M:=M) P a T q ∧ GhFixedHit (M:=M) T q y

def GhHitTests (R V P x : M.Domain) : Prop :=
  ∀ p, (∃ r, M.mem r R ∧ M.mem p r) → ∀ B, M.mem B V →
    ∃ a, M.mem a B ∧ (∃ y, GhRealAnswer (M:=M) R P a y) ∧
      ∀ y, GhRealAnswer (M:=M) R P a y → (M.mem p y ↔ M.mem p x)

variable (tr : ∀ a T q, M.mem a D → GhAllowedHit (M:=M) P a T q → M.TransitiveSet T)
    (tests : GhHitTests (M:=M) R V P x)

include Z tr in
set_option maxHeartbeats 1700000 in
theorem gh_real_answer_relation (R : M.Domain) :
    ∃ F, ∀ a y, Rd_entry_d a y F ↔ M.mem a D ∧ GhRealAnswer (M:=M) R P a y := by
  obtainₛ W,u := ⟪D ∪ R⟫
  obtainₛ F,_rel,read := ⟪a,y ∈ W | a ∈ D ∧ y ∈ R ∧ ∃ T q l,
    rd_entry0_sat_l(a,l,P) ∧ kpair0_sat_l(l,T,q) ∧ GhCutDecodes(T,q,y)⟫ using J
  refine ⟨F,fun a y => (read a y).trans ?_⟩
  constructor
  · rintro ⟨_,_,ad,yr,T,q,l,al,pair,dec⟩
    exact ⟨ad,yr,T,q,⟨l,al,pair⟩,(gh_cut_decodes (tr a T q ad ⟨l,al,pair⟩)).mp dec⟩
  rintro ⟨ad,yr,T,q,⟨l,al,pair⟩,hit⟩
  exact ⟨(u a).mpr (.inl ad),(u y).mpr (.inr yr),ad,yr,T,q,l,al,pair,
    (gh_cut_decodes (tr a T q ad ⟨l,al,pair⟩)).mpr hit⟩

include real ultra cc xr tr tests in
theorem gh_varying_hits :
    ∃ H, M.mem H V ∧ ∀ a, M.mem a H →
      (∃ T q, GhAllowedHit (M:=M) P a T q ∧ GhFixedHit (M:=M) T q x) ∧
      ∀ y, GhRealAnswer (M:=M) R P a y → y = x := by
  obtain ⟨F,law⟩ := gh_real_answer_relation Z tr R
  have read p (hp : ∃ r, M.mem r R ∧ M.mem p r) B (bv : M.mem B V) :
      ∃ a, M.mem a B ∧ GhBitTest (M:=M) F x p a := by
    obtain ⟨a,ab,⟨y,ans⟩,all⟩ := tests p hp B bv
    exact ⟨a,ab,⟨y,(law a y).mpr ⟨ultra.1.1 B bv a ab,ans⟩⟩,
      fun z az => all z ((law a z).mp az).2⟩
  obtain ⟨H,hv,exactly⟩ := gh_witness_vote_real Z real ultra cc xr
    (fun a y ay => ((law a y).mp ay).2.1) read
  refine ⟨H,hv,fun a ah => ?_⟩
  obtain ⟨ax,single⟩ := exactly a ah
  obtain ⟨ad,_,hit⟩ := (law a x).mp ax
  exact ⟨hit,fun y ans => single y ((law a y).mpr ⟨ad,ans⟩)⟩

/-- The height can be checked directly on the ordinal code before
evaluating a real. -/
def GhHitHeight (q α : M.Domain) : Prop :=
  ∃ t z p, Oc_pair_d J α z t ∧ Oc_pair_d J t p q

include real ultra cc xr ty tests in
theorem gh_varying_hit_at_height (ry : Rd_closed_d Y) (wy : M.mem w Y)
    (fixed : ∀ a T q, M.mem a D → GhAllowedHit (M:=M) P a T q →
      T = Y ∧ GhHitHeight Z q α) :
    ∃ H, M.mem H V ∧ ∀ a, M.mem a H →
      ∃ q X E, GhAllowedHit (M:=M) P a Y q ∧ GhCutFrame Z Y w q x α X E := by
  obtain ⟨H,hv,read⟩ := gh_varying_hits Z real ultra cc xr
    (fun a T q ad cand => (fixed a T q ad cand).1.symm ▸ ty) tests
  refine ⟨H,hv,fun a ah => ?_⟩
  obtain ⟨T,q,cand,hit⟩ := (read a ah).1
  obtain ⟨rfl,t,z,p,inner,outer⟩ := fixed a T q (ultra.1.1 H hv a ah) cand
  obtain ⟨β,W,L,frame⟩ := (gh_cut_frames Z ty ry real.1 wy).mp hit
  have copy := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,k,_⟩ := copy
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z outer (gh_pair_cert_ambient Z k)
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z inner (gh_pair_cert_ambient Z h)
  exact ⟨q,W,L,cand,frame⟩

#print axioms gh_real_answer_relation
#print axioms gh_varying_hits
#print axioms gh_varying_hit_at_height
end UltimateL.Intro.RankMarker
