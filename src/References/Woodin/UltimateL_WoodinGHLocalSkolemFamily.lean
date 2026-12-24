import UltimateL_WoodinGHLocalSkolemPick

/-! Bundle the explicit finite formula family into a finite indexed set
of true local operators. Each operator takes a single nested tuple and a
real attempt, even when the source formula has no parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {C R : M.Domain} (cn : Nonempty {y // M.mem y C})
local_alias "N" => rt_model_l C cn

/-- On the exact nested parameter tuple, some attempt finds an actual
witness. The last coordinate is a dummy used for every arity. -/
def GhSkolemResponds {n} (q : UnarySchema n) (G : M.Domain) : Prop :=
  ∀ (ρ : Env N n) (v : Fin (n+1) → N.Domain) t,
    M.mem t C → (∀ i, v i.castSucc = ρ.bound i) →
    Rt_tuple_d (fun i => (v i).val) t → (∃ y, q.denote ρ y) →
    ∃ (r a : M.Domain) (y : N.Domain), M.mem r R ∧ KPair_d M a t r ∧ Rd_entry_d a y.val G ∧ q.denote ρ y

variable {P PR D O X S β B u : M.Domain}

include Z in
set_option maxHeartbeats 1250000 in
/-- The true response operator for a single fixed source query. -/
theorem gh_local_skolem_for_query {n} (q : UnarySchema n)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (rX : M.mem R X) (cX : M.mem C X) (pX : M.mem P X) (prX : M.mem PR X)
    (dX : M.mem D X) (oX : M.mem O X) (uc : M.mem u C) (tc : M.TransitiveSet C)
    (order : M.IsSetCodedWellOrder J O P)
    (single : ∀ p r y z, GhBoundedNameVal (M := M) PR D p r y →
      GhBoundedNameVal (M := M) PR D p r z → y = z)
    (covers : ∀ y, M.mem y C → ∃ p r, M.mem p P ∧ M.mem r R ∧ GhBoundedNameVal (M := M) PR D p r y)
    (bX : M.mem B X) (pairs : M.IsCartesianProduct J B C R) :
    ∃ G, M.mem G X ∧ M.IsSetFunctionFromTo J G B C ∧ GhSkolemResponds (R := R) cn q G := by
  obtain ⟨W,wX,truth⟩ := gh_local_query_truth_table Z q (plain_jensen_limit_rud Z lim up) cX tc cn
  obtain ⟨G,gX,gF,hit⟩ := gh_local_skolem_apply Z lim trS up rX cX pX prX dX oX wX uc order single covers bX pairs
  refine ⟨G,gX,gF,?_⟩
  intro ρ v t tc' vs tuple ⟨y,hy⟩
  obtain ⟨r,a,z,rr,p,zc,az,zt⟩ := hit t y.val tc' y.property ((truth ρ v t y vs tuple).mpr hy)
  exact ⟨r,a,⟨z,zc⟩,rr,p,az,(truth ρ v t ⟨z,zc⟩ vs tuple).mp zt⟩

/-- Natural labels tabulate the actual response graphs. Zero and one
remain available for the retain and ordered-pair instructions. -/
def GhSkolemStock (w z o B T : M.Domain) (Φ : Lr_family) : Prop :=
    M.IsSetFunction J T ∧
      (∀ i F, Rd_entry_d i F T → M.mem i w ∧ i ≠ z ∧ i ≠ o ∧ M.IsSetFunctionFromTo J F B C) ∧
      ∀ q ∈ Φ, ∃ i F, Rd_entry_d i F T ∧ GhSkolemResponds (R := R) cn q.2 F

include Z in
set_option maxHeartbeats 1600000 in
/-- Physically assemble the finite stock by rudimentary pair and insert,
not by a comprehension over the high carrier. The index is finite in
the model and the finite source formulas are an ordinary Lean list. -/
theorem gh_local_skolem_stock {w z o : M.Domain} (Φ : Lr_family)
    (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (_os : M.SuccessorOf o z) (ow : M.mem o w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X)
    (rX : M.mem R X) (cX : M.mem C X) (pX : M.mem P X) (prX : M.mem PR X)
    (dX : M.mem D X) (oX : M.mem O X) (uc : M.mem u C) (tc : M.TransitiveSet C)
    (order : M.IsSetCodedWellOrder J O P)
    (single : ∀ p r y z, GhBoundedNameVal (M := M) PR D p r y →
      GhBoundedNameVal (M := M) PR D p r z → y = z)
    (covers : ∀ y, M.mem y C → ∃ p r, M.mem p P ∧ M.mem r R ∧ GhBoundedNameVal (M := M) PR D p r y)
    (bX : M.mem B X) (pairs : M.IsCartesianProduct J B C R) :
    ∃ T, M.mem T X ∧ GhSkolemStock (R := R) Z cn w z o B T Φ := by
  have tx := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  have ord := hw.isOrdinal K
  have run : ∀ Φ : Lr_family, ∃ n T, M.mem T X ∧ M.mem n w ∧ M.mem o n ∧
      GhSkolemStock (R := R) Z cn w z o B T Φ ∧ ∀ i F, Rd_entry_d i F T → M.mem i n := by
    intro Q
    induction Q with
    | nil =>
      obtain ⟨n,step,nw⟩ := hw.1.2 o ow
      have dead i F (e : Rd_entry_d i F z) : False := by
        obtain ⟨p,_,hp⟩ := e
        exact hz p hp
      exact ⟨n,z,tx w wX z zw,nw,step.predecessor_mem,
        ⟨⟨fun p hp => (hz p hp).elim,fun i F _ e _ => (dead i F e).elim⟩,
          fun i F e => (dead i F e).elim,fun q hq => (List.not_mem_nil hq).elim⟩,
        fun i F e => (dead i F e).elim⟩
    | cons q Q ih =>
      obtain ⟨n,T,tX,nw,on,stock,bound⟩ := ih
      obtain ⟨n',succ,n'w⟩ := hw.1.2 n nw
      obtain ⟨G,gX,gF,ready⟩ := gh_local_skolem_for_query Z cn q.2 lim trS up rX cX pX prX
        dX oX uc tc order single covers bX pairs
      obtain ⟨p,pX',hp⟩ := rud.exists_l K .opair (tx w wX n nw) gX (tx w wX n nw)
      obtain ⟨U,uX,ins⟩ := rd_insert_closed_l K rud tX pX'
      have pair : KPair_d M p n G := by
        obtain ⟨r,hr⟩ := J.total n G
        exact (rd_fun_unique_l Z.1 hp (rd_opair_value_l Z.1 hr)) ▸ hr
      have row i F : Rd_entry_d i F U ↔ Rd_entry_d i F T ∨ (i = n ∧ F = G) := by
        constructor
        · rintro ⟨y,iy,yu⟩
          rcases (ins y).mp yu with yt|rfl
          · exact .inl ⟨y,iy,yt⟩
          · exact .inr (kpair_injective_l M iy pair)
        · rintro (⟨y,iy,yt⟩|⟨rfl,rfl⟩)
          · exact ⟨y,iy,(ins y).mpr (.inl yt)⟩
          · exact ⟨p,pair,(ins p).mpr (.inr rfl)⟩
      have non : ∀ F, ¬ Rd_entry_d n F T := fun F nf => KP.mem_irrefl_d K n (bound n F nf)
      have rel : M.IsSetRelation J U := by
        intro x xu
        rcases (ins x).mp xu with xt|rfl
        · exact stock.1.1 x xt
        · exact ⟨n,G,pair⟩
      have fn : M.IsSetFunction J U := by
        refine ⟨rel,?_⟩
        intro i F F' iF iF'
        rcases (row i F).mp iF with old|⟨rfl,rfl⟩ <;> rcases (row _ _).mp iF' with old'|⟨e,rfl⟩
        · exact stock.1.2 i F F' old old'
        · exact (non F (show Rd_entry_d n F T from e ▸ old)).elim
        · exact (non F' old').elim
        · rfl
      have on' := (ord.mem n'w).transitive n succ.predecessor_mem o on
      refine ⟨n',U,uX,n'w,on',⟨fn,?_,?_⟩,?_⟩
      · intro i F iF
        rcases (row i F).mp iF with old|⟨rfl,rfl⟩
        · exact stock.2.1 i F old
        · exact ⟨nw,fun e => hz o (e ▸ on),fun e => KP.mem_irrefl_d K o (e ▸ on),gF⟩
      · intro q' qq
        rcases (List.mem_cons.mp qq) with rfl|qq
        · exact ⟨n,G,(row n G).mpr (.inr ⟨rfl,rfl⟩),ready⟩
        · obtain ⟨i,F,iF,sound⟩ := stock.2.2 q' qq
          exact ⟨i,F,(row i F).mpr (.inl iF),sound⟩
      · intro i F iF
        rcases (row i F).mp iF with old|⟨rfl,rfl⟩
        · exact (ord.mem n'w).transitive n succ.predecessor_mem i (bound i F old)
        · exact succ.predecessor_mem
  obtain ⟨_,T,tX,_,_,stock,_⟩ := run Φ
  exact ⟨T,tX,stock⟩

#print axioms gh_local_skolem_for_query
#print axioms gh_local_skolem_stock
end UltimateL.Intro.RankMarker
