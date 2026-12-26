import UltimateL_WoodinGHCodingGame
import UltimateL_WoodinGHConeRead

/-! A Moschovakis game. A row is valid if every selected real
is allowed. The second player must improve the first gap of
any valid row. All ordinals and strategies are internal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)

set_predicate GhSafe / ghSafe_m (R U A p) in M :=
  ⟪∀ x ∈ R, rd_entry0_sat_l(p,x,U) → x ∈ A⟫

set_predicate GhMeets / ghMeets_m (R F U p i) in M :=
  ⟪∃ x ∈ R, rd_entry0_sat_l(p,x,U) ∧ rd_entry0_sat_l(x,i,F)⟫

set_predicate GhImproves / ghImproves_m (R θ F U A p q) in M :=
  ⟪GhSafe(R,U,A,p) → GhSafe(R,U,A,q) ∧
    ∀ i ∈ θ, (∀ j ∈ i, GhMeets(R,F,U,p,j)) → GhMeets(R,F,U,q,i)⟫

include real in
theorem gh_cover_game (ad : AD_d J) (θ F U A : M.Domain) :
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d q p f →
      ¬ GhImproves (M := M) R θ F U A p q) ∨
    (∃ f, Map (M := M) ω R f ∧ ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d p q f →
      GhImproves (M := M) R θ F U A p q) := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  let t := clock.turns
  obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
    Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ ¬ GhImproves(R,θ,F,U,A,x,y)⟫ using J
  rcases (ad_iff_l J Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,map,_,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine .inl ⟨f,map,fun x _ y _ yx => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    obtain rfl := re_unique_l J Z.1 rx' rx
    obtain rfl := re_unique_l J Z.1 ry' ry

    exact law
  · have cover (j : M.Domain) (jw : M.mem j ω) (turn : Gm_turn_d J true ω j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo J r ω ω ∧ Re_d J L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    refine .inr ⟨f,map,fun x xr y yr xy => ?_⟩
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2

    exact Classical.byContradiction fun h =>
      win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,h⟩)


/-- Specifications for the finite-path decoder constructed below.
The diagonal call may filter replies according to the target real.
It suffices to keep the reply at the target's own rank. -/
structure GhCoverOps (ω R θ F U : M.Domain) : Prop where
  add : ∀ p x, M.mem p R → M.mem x R → ∃ q, M.mem q R ∧
    ∀ y, M.mem y R → (Rd_entry_d q y U ↔ y = x ∨ Rd_entry_d p y U)
  collect : ∀ f, Map (M := M) ω R f → ∃ s, M.mem s R ∧
    ∀ y, M.mem y R → (Rd_entry_d s y U ↔
      ∃ q, M.mem q R ∧ ∃ p, M.mem p R ∧ Rd_entry_d q p f ∧ Rd_entry_d p y U)
  diagonal : ∀ f, Map (M := M) ω R f → ∃ keep : M.Domain → M.Domain → Prop,
    (∀ y j, Rd_entry_d y j F → keep y j) ∧ ∃ B s, M.mem s R ∧
    (∀ i, M.mem i θ → ∃ p, M.mem p R ∧ Rd_entry_d i p B) ∧
    (∀ i p, M.mem i θ → M.mem p R → Rd_entry_d i p B →
      ∃ r, M.mem r R ∧ Rd_entry_d r p f ∧ ∀ y, M.mem y R → (Rd_entry_d r y U ↔
        ∃ j, M.mem j i ∧ keep y j ∧ ∃ q, M.mem q R ∧ Rd_entry_d j q B ∧ Rd_entry_d q y U)) ∧
    ∀ y, M.mem y R → (Rd_entry_d s y U ↔
      ∃ i, M.mem i θ ∧ ∃ p, M.mem p R ∧ Rd_entry_d i p B ∧ Rd_entry_d p y U)

def GhCoverGoal (R θ F U A : M.Domain) : Prop :=
  ∃ p, M.mem p R ∧ GhSafe (M := M) R U A p ∧ ∀ i, M.mem i θ → GhMeets (M := M) R F U p i

variable (ord : M.IsOrdinal θ) (ops : GhCoverOps (M := M) ω R θ F U)
    (hit : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F)

include Z ord ops hit in
theorem gh_collect_cover {f} (map : Map (M := M) ω R f)
    (win : ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d q p f →
      ¬ GhImproves (M := M) R θ F U A p q) : GhCoverGoal (M := M) R θ F U A := by
  obtain ⟨s,sr,read⟩ := ops.collect f map
  have safe : GhSafe (M := M) R U A s := by
    intro y yr sy
    obtain ⟨q,qr,p,pr,qp,py⟩ := (read y yr).mp sy
    exact (show GhSafe (M := M) R U A p from Classical.byContradiction fun h =>
      win p pr q qr qp fun a => (h a).elim) y yr py
  refine ⟨s,sr,safe,?_⟩
  intro k kt
  apply Classical.byContradiction
  intro no
  obtainₛ D,d := ⟪a ∈ θ | ¬ GhMeets(R,F,U,s,a)⟫
  obtain ⟨i,id,min⟩ := KP.mem_minimal_exists_d K ⟨k,(d k).mpr ⟨kt,no⟩⟩
  obtain ⟨it,miss⟩ := (d i).mp id
  obtain ⟨x,xr,xa,xi⟩ := hit i it
  obtain ⟨q,qr,add⟩ := ops.add s x sr xr
  obtain ⟨p,pr,qp⟩ := map.1.2.1 q qr
  apply win p pr q qr qp
  intro _
  refine ⟨fun y yr yq => ((add y yr).mp yq).elim (fun e => e.symm ▸ xa)
    (safe y yr),fun j jt pref => ?_⟩
  rcases KP.ordinal_trichotomy_l K (ord.mem jt) (ord.mem it) with rfl | ji | ij
  · exact ⟨x,xr,(add x xr).mpr (.inl rfl),xi⟩
  · have meet : GhMeets (M := M) R F U s j :=
      Classical.byContradiction fun h => min j ((d j).mpr ⟨jt,h⟩) ji
    obtain ⟨y,yr,sy,yj⟩ := meet
    exact ⟨y,yr,(add y yr).mpr (.inr sy),yj⟩
  · obtain ⟨y,yr,py,yi⟩ := pref i ij
    exact (miss ⟨y,yr,(read y yr).mpr ⟨q,qr,p,pr,qp,py⟩,yi⟩).elim


set_predicate GhStageOK / ghStageOK_m (R F U A B i) in M :=
  ⟪∀ p ∈ R, rd_entry0_sat_l(i,p,B) → GhSafe(R,U,A,p) ∧ GhMeets(R,F,U,p,i)⟫

include Z ord ops in
theorem gh_diagonal_cover {f} (map : Map (M := M) ω R f)
    (win : ∀ p, M.mem p R → ∀ q, M.mem q R → Rd_entry_d p q f →
      GhImproves (M := M) R θ F U A p q) : GhCoverGoal (M := M) R θ F U A := by
  obtain ⟨_,kept,B,s,sr,total,step,read⟩ := ops.diagonal f map
  have all i (it : M.mem i θ) : GhStageOK (M := M) R F U A B i := by
    apply Classical.byContradiction
    intro no
    obtainₛ D,d := ⟪j ∈ θ | ¬ GhStageOK(R,F,U,A,B,j)⟫
    obtain ⟨j,jd,min⟩ := KP.mem_minimal_exists_d K ⟨i,(d i).mpr ⟨it,no⟩⟩
    obtain ⟨jt,bad⟩ := (d j).mp jd
    have ih k (kj : M.mem k j) : GhStageOK (M := M) R F U A B k :=
      Classical.byContradiction fun h => min k ((d k).mpr ⟨ord.transitive j jt k kj,h⟩) kj
    apply bad
    intro p pr jp
    obtain ⟨r,rr,rp,eq⟩ := step j p jt pr jp
    have ok : GhSafe (M := M) R U A r := by
      intro y yr ry
      obtain ⟨k,kj,_,q,qr,kq,qy⟩ := (eq y yr).mp ry
      exact (ih k kj q qr kq).1 y yr qy
    have h := win r rr p pr rp ok
    refine ⟨h.1,h.2 j jt (fun k kj => ?_)⟩
    obtain ⟨q,qr,kq⟩ := total k (ord.transitive j jt k kj)
    obtain ⟨y,yr,qy,yk⟩ := (ih k kj q qr kq).2
    exact ⟨y,yr,(eq y yr).mpr ⟨k,kj,kept y k yk,q,qr,kq,qy⟩,yk⟩
  refine ⟨s,sr,?_,?_⟩
  · intro y yr sy
    obtain ⟨i,it,p,pr,ip,py⟩ := (read y yr).mp sy
    exact (all i it p pr ip).1 y yr py
  · intro i it
    obtain ⟨p,pr,ip⟩ := total i it
    obtain ⟨y,yr,py,yi⟩ := (all i it p pr ip).2
    exact ⟨y,yr,(read y yr).mpr ⟨i,it,p,pr,ip,py⟩,yi⟩

include real ord ops hit in
theorem gh_cover_of_ops (ad : AD_d J) : GhCoverGoal (M := M) R θ F U A := by
  rcases gh_cover_game Z real ad θ F U A with ⟨f,map,win⟩ | ⟨f,map,win⟩
  · exact gh_collect_cover Z ord ops hit map win
  · exact gh_diagonal_cover Z ord ops map win

#print axioms gh_cover_game
#print axioms gh_collect_cover
#print axioms gh_diagonal_cover
#print axioms gh_cover_of_ops
end UltimateL.Intro.RankMarker
