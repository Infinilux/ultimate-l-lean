import UltimateL_WoodinGHSlidingColumn
import UltimateL_WoodinGHLocalFiniteHull
import UltimateL_WoodinGHNestedReady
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

def GhSlideCatalog (U D : M.Domain) (Φ : Lr_family) : Prop :=
  (∀ q ∈ Φ, ∃ W, M.mem W D ∧ GhSlideColumn U q.2 W) ∧
  ∀ W, M.mem W D → ∃ q ∈ Φ, GhSlideColumn U q.2 W

include Z in
theorem gh_slide_catalog (tu : M.TransitiveSet U)
    (un : Nonempty {x // M.mem x U}) (Φ : Lr_family) :
    ∃ D, GhSlideCatalog U D Φ := by
  induction Φ with
  | nil =>
    obtain ⟨D,e⟩ := KP.exists_empty K
    exact ⟨D,fun _ h => (List.not_mem_nil h).elim,fun W h => (e W h).elim⟩
  | cons q Φ ih =>
    obtain ⟨H,loc,back⟩ := ih
    obtain ⟨W,ok⟩ := gh_slide_column Z q.2 tu un
    obtainₛ D,mem := ⟪H ∪ {W}⟫
    refine ⟨D,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|inΦ
      · exact ⟨W,(mem W).mpr (.inr rfl),ok⟩
      obtain ⟨V,vh,yes⟩ := loc r inΦ
      exact ⟨V,(mem V).mpr (.inl vh),yes⟩
    · intro V vd
      rcases (mem V).mp vd with vh|rfl
      · obtain ⟨r,hr,yes⟩ := back V vh
        exact ⟨r,List.mem_cons_of_mem _ hr,yes⟩
      exact ⟨q,List.mem_cons_self ..,ok⟩

set_predicate GhSlideClosed / ghSlideClosed_m (D C H) in M :=
  ⟪(∀ a ∈ H, ∀ b ∈ H, ∃ p ∈ H, kpair0_sat_l(p,a,b)) ∧
    ∀ W ∈ D, ∀ t ∈ H, ∀ y ∈ C, GhSlideCell(W,C,t,y) → ∃ z ∈ H, GhSlideCell(W,C,t,z)⟫

include Z in
private theorem slide_tuple_mem {H : M.Domain}
    (pair : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    {n : Nat} (v : Fin (n+1) → M.Domain) (inside : ∀ i, M.mem (v i) H) :
    ∃ t, M.mem t H ∧ Rt_tuple_d v t := by
  induction n with
  | zero => exact ⟨v 0,inside 0,rfl⟩
  | succ n ih =>
    obtain ⟨t,th,h⟩ := ih (fun i => v i.succ) (fun i => inside i.succ)
    obtain ⟨p,pp⟩ := J.total (v 0) t
    exact ⟨p,pair p (v 0) t (inside 0) th pp,t,pp,h⟩


include Z in
theorem gh_slide_queries {Φ : Lr_family} (cat : GhSlideCatalog U D Φ)
    (cu : M.mem C U) (tc : M.TransitiveSet C) (sub : M.MemberSubset H C)
    (sH : M.mem S H) (sc : M.mem S C) (closed : GhSlideClosed D C H) :
    GhHullQueries sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩ Φ := by
  have pairH p a b (ah : M.mem a H) (bh : M.mem b H) (ab : KPair_d M p a b) : M.mem p H := by
    obtain ⟨q,qh,aq⟩ := closed.1 a ah b bh
    exact J.unique aq ab ▸ qh
  intro q member ρ witness
  let η := image_env_l (ghHullInc sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩) ρ
  let v : Fin (q.1+1) → {y // M.mem y C} := Fin.lastCases ⟨S,sc⟩ η.bound
  have eq j : v j.castSucc = η.bound j := Fin.lastCases_castSucc ..
  have vlast : v (Fin.last q.1) = ⟨S,sc⟩ := Fin.lastCases_last ..
  have vh : ∀ j, M.mem (v j).val H := by
    apply Fin.lastCases
    · rw [vlast]
      exact sH
    · intro j
      rw [eq j]
      exact (ρ.bound j).property
  obtain ⟨t,th,tp⟩ := slide_tuple_mem Z pairH (fun i => (v i).val) vh
  obtain ⟨W,wd,col⟩ := cat.1 q member
  let cn : Nonempty {y // M.mem y C} := ⟨⟨S,sc⟩⟩
  have same (y : (rt_model_l C cn).Domain) :
      GhSlideCell W C t y.val ↔ q.2.denote η y := by
    have tr : q.2.denote (rt_env_l cn Fin.castSucc v) y ↔ q.2.denote η y :=
      (UnarySchema.denote_iff q.2 _ y).trans
        ((Formula.closed_env_l _ q.2.code.closed (ρ := (rt_env_l cn Fin.castSucc v).push y) (η := η.push y) (funext (Fin.cases rfl eq))).trans
          (UnarySchema.denote_iff q.2 _ y).symm)
    rw [col C cu tc cn t (sub _ th) y,← tr]
    exact ⟨fun ⟨a,at',yes⟩ => rt_env_inj_l at' tp ▸ yes,fun h => ⟨v,tp,h⟩⟩
  obtain ⟨y,yes⟩ := witness
  obtain ⟨x,xh,ok⟩ := closed.2 W wd t th y.val y.property ((same y).mpr yes)
  exact ⟨⟨x,xh⟩,(same ⟨x,sub x xh⟩).mp ok⟩

#print axioms gh_slide_catalog
#print axioms gh_slide_queries
end UltimateL.Intro.RankMarker
