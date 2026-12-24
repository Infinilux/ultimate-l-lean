import UltimateL_WoodinGHNormQueryRules
import UltimateL_WoodinGHNormNamedHull

/-! The finite shelf is compiled into one actual internal algebra on a
transitive object D. Label zero pairs two inputs if their pair belongs
to D; nonzero labels apply the corresponding true witness graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1200000

private set_predicate ShelfEdge / shelfEdge_m (w e DD T L q z) in M using Z.1 :=
  ⟪∃ i ∈ w, ∃ p ∈ DD, kpair0_sat_l(q,i,p) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(i,e) ∧ Formula.satisfies_extensionalEq_iff_eq(p,z)) ∨
     ∃ G ∈ L, rd_entry0_sat_l(i,G,T) ∧ rd_entry0_sat_l(p,z,G))⟫

structure GhNormShelfOps (w e D T DD keys ops : M.Domain) : Prop where
  pairs : M.IsCartesianProduct J DD D D
  keyspec : M.IsCartesianProduct J keys w DD
  eval : ∀ i a b y, M.mem i w → M.mem a D → M.mem b D → M.mem y D →
    (GhNormDagOp (M:=M) DD keys ops i a b y ↔
      (i=e ∧ KPair_d M y a b) ∨ ∃ G p, Rd_entry_d i G T ∧ KPair_d M p a b ∧ Rd_entry_d p y G)

variable {w e D T DD keys ops V U : M.Domain}
include Z in
theorem gh_norm_successor_shelf_ops (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (wu : M.mem w U) (eu : M.mem e U) (du : M.mem D U) (tu : M.mem T U) :
    ∃ DD keys ops, M.mem DD U ∧ M.mem keys U ∧ M.mem ops U ∧ GhNormShelfOps Z w e D T DD keys ops := by
  have rud := (jh_step_spec_l K₁ step).1
  obtain ⟨DD,pu,pairs⟩ := gh_club_product Z rud du du
  obtain ⟨keys,ku,ks⟩ := gh_club_product Z rud wu pu
  obtain ⟨L,lu,lr⟩ := rud.exists_l K .range tu tu tu
  have rng G : M.mem G L ↔ ∃ i, Rd_entry_d i G T := lr G
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ shelfEdge_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .disj
      (.conj (.atom _ _ _) (.atom _ _ _)) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env M 5 := ⟨fun i=>[w,e,DD,T,L].get i,fun _=>w⟩
  obtain ⟨ops,ou,table⟩ := gh_norm_successor_binary Z tv step ku du φ ρ
    (Fin.cases wu (Fin.cases eu (Fin.cases pu (Fin.cases tu (Fin.cases lu (fun i=>i.elim0))))))
  have read q z (qk : M.mem q keys) (zd : M.mem z D) : Rd_entry_d q z ops ↔ ShelfEdge (M:=M) w e DD T L q z := by
    rw [table q z qk zd];simp only [φ,schema_eval,shelfEdge_sat_l Z];rfl
  refine ⟨DD,keys,ops,pu,ku,ou,⟨pairs,ks,?_⟩⟩
  intro i a b y iw ad bd yd
  constructor
  · rintro ⟨p,pd,q,qk,ab,iq,row⟩
    obtain ⟨j,_,p',_,iq',cases⟩ := (read q y qk yd).mp row
    obtain ⟨rfl,rfl⟩ := J.injective iq iq'
    rcases cases with ⟨rfl,rfl⟩|⟨G,_,ij,py⟩
    · exact .inl ⟨rfl,ab⟩
    · exact .inr ⟨G,p,ij,ab,py⟩
  · intro h
    obtain ⟨p,ab⟩ := J.total a b
    obtain ⟨q,iq⟩ := J.total i p
    have pd := (pairs p).mpr ⟨a,ad,b,bd,ab⟩
    have qk := (ks q).mpr ⟨i,iw,p,pd,iq⟩
    refine ⟨p,pd,q,qk,ab,iq,(read q y qk yd).mpr ⟨i,iw,p,pd,iq,?_⟩⟩
    rcases h with ⟨ie,ab'⟩|⟨G,p',ig,ab',py⟩
    · exact .inl ⟨ie,J.unique ab ab'⟩
    · obtain rfl := J.unique ab ab'
      exact .inr ⟨G,(rng G).mpr ⟨i,ig⟩,ig,py⟩

theorem GhNormShelfOps.single {A R : M.Domain} {nz : Nonempty {x // M.mem x A}} {Φ : Lr_family}
    (opspec : GhNormShelfOps Z w e D T DD keys ops) (s : GhNormQueryShelf Z nz w e R T Φ)
    {i a b x y : M.Domain} (iw : M.mem i w) (ad : M.mem a D) (bd : M.mem b D)
    (xd : M.mem x D) (yd : M.mem y D) (op : GhNormDagOp (M:=M) DD keys ops i a b x)
    (op' : GhNormDagOp (M:=M) DD keys ops i a b y) : x=y := by
  rcases (opspec.eval i a b x iw ad bd xd).mp op with ⟨eq,px⟩|⟨G,p,ig,ab,px⟩ <;>
    rcases (opspec.eval i a b y iw ad bd yd).mp op' with ⟨eq',py⟩|⟨L,q,il,ab',py⟩
  · exact J.unique px py
  · exact ((s.label i L il).2.1 eq).elim
  · exact ((s.label i G ig).2.1 eq').elim
  · obtain rfl := s.funs.2 i G L ig il
    obtain rfl := J.unique ab ab'
    exact (s.label i _ ig).2.2.2 _ _ _ px py

#print axioms gh_norm_successor_shelf_ops
#print axioms GhNormShelfOps.single
end UltimateL.Intro.RankMarker
