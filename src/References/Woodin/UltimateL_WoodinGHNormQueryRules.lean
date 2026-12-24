import UltimateL_WoodinGHNormSuccessorTupleSkolem
import UltimateL_WoodinGHNormEnclosureChart
import UltimateL_WoodinGHLocalSkolemFamily

/-! A finite shelf of true witness rules for a transitive object of the
successor. Actual nested argument tuples are not required to lie in that
object. When a query is true, its argument tuple belongs to the genuine
range of the query's original truth table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1400000

def GhNormAnswers {A : M.Domain} (nz : Nonempty {x // M.mem x A}) (R : M.Domain)
    {n : Nat} (q : UnarySchema n) (G : M.Domain) : Prop :=
  ∀ (ρ : Env (rt_model_l A nz) n) (v : Fin (n+1) → (rt_model_l A nz).Domain) t,
    (∀ i, v i.castSucc = ρ.bound i) → Rt_tuple_d (fun i=>(v i).val) t → (∃ y, q.denote ρ y) →
    ∃ (r a : M.Domain) (y : (rt_model_l A nz).Domain), M.mem r R ∧ KPair_d M a t r ∧ Rd_entry_d a y.val G ∧ q.denote ρ y

structure GhNormQueryShelf {A : M.Domain} (nz : Nonempty {x // M.mem x A})
    (w e R T : M.Domain) (Φ : Lr_family) : Prop where
  funs : M.IsSetFunction J T
  label : ∀ i G, Rd_entry_d i G T → M.mem i w ∧ i≠e ∧ M.IsSetFunction J G
  answers : ∀ q ∈ Φ, ∃ i G, Rd_entry_d i G T ∧ GhNormAnswers nz R q.2 G

variable {V U R A W Q C O : M.Domain}
include Z in
private theorem one_rule {n : Nat} (q : UnarySchema n) (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (ru : M.mem R U) (au : M.mem A U) (ta : M.TransitiveSet A) (nz : Nonempty {x // M.mem x A})
    (wu : M.mem W U) (qu : M.mem Q U) (cu : M.mem C U) (ou : M.mem O U) (order : M.IsSetCodedWellOrder J O W)
    (single : ∀ p r a b, GhBoundedNameVal Q C p r a → GhBoundedNameVal Q C p r b → a=b)
    (covers : ∀ y, M.mem y A → ∃ p r, M.mem p W ∧ M.mem r R ∧ GhBoundedNameVal Q C p r y) :
    ∃ G, M.mem G U ∧ M.IsSetFunction J G ∧ GhNormAnswers nz R q G := by
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨F,fu,truth⟩ := gh_local_query_truth_table Z q rud au ta nz
  obtain ⟨T,tu,tr⟩ := rud.exists_l K .range fu fu fu
  have rng t : M.mem t T ↔ ∃ y, Rd_entry_d y t F := tr t
  obtain ⟨B,bu,br⟩ := gh_club_product Z rud tu ru
  obtain ⟨u,ua⟩ := nz
  obtain ⟨G,gu,gf,good⟩ := gh_norm_successor_tuple_skolem_apply Z tv step ru au wu qu cu ou fu ua
    order single covers tu bu br
  refine ⟨G,gu,gf.1,?_⟩
  rintro ρ v t vs tp ⟨y,hy⟩
  have yt := (truth ρ v t y vs tp).mpr hy
  obtain ⟨r,a,z,rr,rt,za,az,zt⟩ := good t y.val ((rng t).mpr ⟨y.val,yt⟩) y.property yt
  exact ⟨r,a,⟨z,za⟩,rr,rt,az,(truth ρ v t ⟨z,za⟩ vs tp).mp zt⟩

include Z in
theorem gh_norm_successor_query_shelf {w e : M.Domain} (Φ : Lr_family) (hw : M.IsOmega w)
    (ee : ∀ t, ¬M.mem t e) (ew : M.mem e w) (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (wr : M.mem w U) (ru : M.mem R U) (au : M.mem A U) (ta : M.TransitiveSet A) (nz : Nonempty {x // M.mem x A})
    (wu : M.mem W U) (qu : M.mem Q U) (cu : M.mem C U) (ou : M.mem O U) (order : M.IsSetCodedWellOrder J O W)
    (single : ∀ p r a b, GhBoundedNameVal Q C p r a → GhBoundedNameVal Q C p r b → a=b)
    (covers : ∀ y, M.mem y A → ∃ p r, M.mem p W ∧ M.mem r R ∧ GhBoundedNameVal Q C p r y) :
    ∃ T, M.mem T U ∧ GhNormQueryShelf Z nz w e R T Φ := by
  have rud := (jh_step_spec_l K₁ step).1
  have tr := jh_step_transitive_l K₁ tv step
  have ord := hw.isOrdinal K
  have all : ∀ qs : Lr_family, ∃ k T, M.mem T U ∧ M.mem k w ∧ M.mem e k ∧ GhNormQueryShelf Z nz w e R T qs ∧
      ∀ i G, Rd_entry_d i G T → M.mem i k := by
    intro qs
    induction qs with
    | nil =>
      obtain ⟨d,sd,dw⟩ := hw.1.2 e ew
      have dead i G (h : Rd_entry_d i G e) : False := h.elim fun u h=>ee u h.2
      exact ⟨d,e,tr w wr e ew,dw,sd.predecessor_mem,
        ⟨⟨fun p h=>(ee p h).elim,fun i G G' h _=>(dead i G h).elim⟩,
          fun i G h=>(dead i G h).elim,fun q h=>(List.not_mem_nil h).elim⟩,
        fun i G h=>(dead i G h).elim⟩
    | cons q qs ih =>
      obtain ⟨k,T,tu,kw,ek,stock,bd⟩ := ih
      obtain ⟨k',sk,kw'⟩ := hw.1.2 k kw
      obtain ⟨G,gu,gf,ans⟩ := one_rule Z q.2 tv step ru au ta nz wu qu cu ou order single covers
      obtain ⟨p,op⟩ := J.total k G
      have ku := tr w wr k kw
      have pu := rud .opair k G k ku gu ku p (rd_opair_value_l Z.1 op)
      obtain ⟨Y,yu,ins⟩ := rd_insert_closed_l K rud tu pu
      have row i L : Rd_entry_d i L Y ↔ Rd_entry_d i L T ∨ (i=k ∧ L=G) := by
        constructor
        · rintro ⟨b,ib,by'⟩
          rcases (ins b).mp by' with bt|rfl
          · exact .inl ⟨b,ib,bt⟩
          · exact .inr (J.injective ib op)
        · rintro (⟨b,ib,bt⟩|⟨rfl,rfl⟩)
          · exact ⟨b,ib,(ins b).mpr (.inl bt)⟩
          · exact ⟨p,op,(ins p).mpr (.inr rfl)⟩
      have no L (h : Rd_entry_d k L T) := KP.mem_irrefl_d K k (bd k L h)
      have fn : M.IsSetFunction J Y := by
        refine ⟨?_,?_⟩
        · intro p' py
          rcases (ins p').mp py with h|rfl
          · exact stock.funs.1 p' h
          · exact ⟨k,G,op⟩
        · intro i a b ia ib
          rcases (row i a).mp ia with h|⟨rfl,rfl⟩ <;> rcases (row _ b).mp ib with h'|⟨eq,rfl⟩
          · exact stock.funs.2 i a b h h'
          · exact (no a (eq ▸ h)).elim
          · exact (no b h').elim
          · rfl
      refine ⟨k',Y,yu,kw',(sk e).mpr (.inl ek),⟨fn,?_,?_⟩,?_⟩
      · intro i L h
        rcases (row i L).mp h with old|⟨rfl,rfl⟩
        · exact stock.label i L old
        · exact ⟨kw,fun eq=>ee e (eq ▸ ek),gf⟩
      · intro q' h
        rcases (List.mem_cons.mp h) with rfl|old
        · exact ⟨k,G,(row k G).mpr (.inr ⟨rfl,rfl⟩),ans⟩
        · obtain ⟨i,L,il,find⟩ := stock.answers q' old
          exact ⟨i,L,(row i L).mpr (.inl il),find⟩
      · intro i L h
        rcases (row i L).mp h with old|⟨rfl,rfl⟩
        · exact (sk i).mpr (.inl (bd i L old))
        · exact sk.predecessor_mem
  obtain ⟨_,T,tu,_,_,st,_⟩ := all Φ
  exact ⟨T,tu,st⟩

#print axioms gh_norm_successor_query_shelf
end UltimateL.Intro.RankMarker
