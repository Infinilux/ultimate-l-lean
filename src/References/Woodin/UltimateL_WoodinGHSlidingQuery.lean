import UltimateL_WoodinGHLocalFiniteHull
import UltimateL_WoodinGHNestedReady

/-! At a genuine directed cover, local truth of one finite list of
queries suffices only for queries whose positive instances persist
between the ambient transitive levels. This explicitly records that
condition instead of assuming unbounded first-order absoluteness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
variable {S β U H : M.Domain}

def GhSlidingQueryCover (S β U H : M.Domain) (Φ : Lr_family) : Prop :=
  ∀ l : List M.Domain, (∀ y ∈ l, M.mem y H) → ∀ a, M.mem a β →
    ∃ d C T, M.mem d β ∧ M.mem a d ∧ Ja_d S d C ∧ M.mem T U ∧
      M.MemberSubset T H ∧ (∀ y ∈ l, M.mem y T) ∧
      ∃ (tc : M.MemberSubset T C) (st : M.mem S T) (sc : M.mem S C),
        GhHullQueries tc ⟨⟨S,st⟩⟩ ⟨⟨S,sc⟩⟩ Φ

noncomputable def GhActualStageRead {n : Nat} (q : UnarySchema n) {S T : M.Domain}
    (st : M.mem S T) (v : Fin n → M.Domain) (y : M.Domain) : Prop :=
  ∃ hv : ∀ i, M.mem (v i) T, ∃ hy : M.mem y T,
    q.denote (⟨fun i => ⟨v i,hv i⟩,fun _ => ⟨S,st⟩⟩ : Env (rt_model_l T ⟨⟨S,st⟩⟩) n) ⟨y,hy⟩

/-- Absorption of the same positive witness by high genuine Jensen
stages, and re-verification of any of their positive witnesses above. -/
def GhStageQueryStability {n : Nat} (q : UnarySchema n) (sU : M.mem S U) (β : M.Domain) : Prop :=
  (∀ d C, M.mem d β → Ja_d S d C → ∀ sC : M.mem S C,
    ∀ v y, GhActualStageRead q sC v y → GhActualStageRead q sU v y) ∧
  ∀ v y, GhActualStageRead q sU v y → ∃ a, M.mem a β ∧
    ∀ d C, M.mem d β → M.mem a d → Ja_d S d C → ∀ sC : M.mem S C,
      GhActualStageRead q sC v y

set_option maxHeartbeats 1250000 in
theorem gh_directed_query_hull
    (hu : M.MemberSubset H U) (sH : M.mem S H) (sU : M.mem S U)
    {Φ : Lr_family} (cover : GhSlidingQueryCover S β U H Φ)
    (stable : ∀ q ∈ Φ, GhStageQueryStability q.2 sU β) :
    GhHullQueries hu ⟨⟨S,sH⟩⟩ ⟨⟨S,sU⟩⟩ Φ := by
  intro q qm ρ wit
  obtain ⟨y,yes⟩ := wit
  let v : Fin q.1 → M.Domain := fun i => (ρ.bound i).val
  let l := List.ofFn v
  have lH : ∀ z ∈ l, M.mem z H := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (ρ.bound i).property
  have init : GhActualStageRead q.2 sU v y.val :=
    ⟨fun i => hu _ (ρ.bound i).property,y.property,Iff.mp (by rfl) yes⟩
  obtain ⟨a,ab,event⟩ := (stable q qm).2 v y.val init
  obtain ⟨d,C,T,db,ad,jc,_,tH,lT,tc,st,sc,localClosed⟩ := cover l lH a ab
  let ρT : Env (rt_model_l T ⟨⟨S,st⟩⟩) q.1 :=
    ⟨fun i => ⟨v i,lT (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩,fun _ => ⟨S,st⟩⟩
  obtain ⟨_,yc,atC⟩ := event d C db ad jc sc
  have atC' : q.2.denote (image_env_l (ghHullInc tc ⟨⟨S,st⟩⟩ ⟨⟨S,sc⟩⟩) ρT) ⟨y.val,yc⟩ := atC
  obtain ⟨b,by'⟩ := localClosed q qm ρT ⟨⟨y.val,yc⟩,atC'⟩
  have positive : GhActualStageRead q.2 sc v b.val :=
    ⟨fun i => tc _ (ρT.bound i).property,tc _ b.property,by'⟩
  obtain ⟨_,bu,out⟩ := (stable q qm).1 d C db jc sc v b.val positive
  exact ⟨⟨b.val,tH _ b.property⟩,out⟩

#print axioms gh_directed_query_hull
end UltimateL.Intro.RankMarker
