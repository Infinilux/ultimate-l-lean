import UltimateL_WoodinGHNormSuccessorDiagonal

/-! In a genuine Jensen successor, a real naming of a family of sets of
reals extends *internally* to one of its whole transitive seed. Every proper
descendant of a Baire real is already in the first rud step of omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2300000
variable {w R f g V U S P F : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

theorem gh_norm_partial_names_of_surjection {R X F : M.Domain}
    (fn : M.IsSetFunctionFromTo J F R X) (onto : M.IsSetSurjectiveOnto J F R X) :
    GhNormPartialNames (M:=M) R X F :=
  ⟨onto,fun r _ x _ y _ rx ry => (gh_norm_obj_eq Z).mpr (fn.1.2 r x y rx ry)⟩

private def Covered (R U : M.Domain) (p : M.Domain → Prop) :=
  ∃ A F, M.mem A U ∧ M.mem F U ∧ GhNormPartialNames (M:=M) R A F ∧ ∀ x, p x → M.mem x A

private theorem names_cover {A : M.Domain} (au : M.mem A U) (fu : M.mem F U)
    (names : GhNormPartialNames (M:=M) R A F) : Covered (M:=M) R U (fun x=>M.mem x A) :=
  ⟨A,F,au,fu,names,fun _ => id⟩

include real idx in
private theorem covered_union {p q : M.Domain → Prop} (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (left : Covered (M:=M) R U p) (right : Covered (M:=M) R U q) :
    Covered (M:=M) R U (fun x=>p x ∨ q x) := by
  obtain ⟨A,F,au,fu,nf,pa⟩ := left
  obtain ⟨B,G,bu,gu,ng,qb⟩ := right
  obtain ⟨AB,H,u,ab,hu,nh⟩ := gh_norm_successor_union_cover Z real idx tv level ru au bu fu nf gu ng
  exact ⟨AB,H,u,hu,nh,fun x h=> (ab x).mpr (h.imp (pa x) (qb x))⟩

include real in
private theorem omega_cover (tv : M.TransitiveSet V) (level : Jh_step_d V U) (ru : M.mem R U) :
    M.mem w U ∧ ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R w H := by
  have rud := (jh_step_spec_l (ZF.models_kpi_l Z) level).1
  have tr := jh_step_transitive_l (ZF.models_kpi_l Z) tv level
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨e,_,ew⟩ := real.1.1.1
  let φ : Delta0BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)
                                    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _=>e,fun _=>e⟩
  obtain ⟨H,hu,hh⟩ := gh_norm_successor_binary Z tv level ru wu φ ρ (fun _=>tr w wu e ew)
  have read {x i} (xr : M.mem x R) (iw : M.mem i w) : Rd_entry_d x i H ↔ Rd_entry_d e i x := by
    rw [hh x i xr iw];simp only [φ,schema_eval,rd_entry0_sat_l Z.1];rfl
  refine ⟨wu,H,hu,?_,fun r rr i iw j jw ri rj => (gh_norm_obj_eq Z).mpr
    (((real.2 r).mp rr).1.2 e i j ((read rr iw).mp ri) ((read rr jw).mp rj))⟩
  intro i iw
  obtain ⟨x,xf,h⟩ := fn0_constant_l K (A:=w) iw
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact ⟨x,xr,(read xr iw).mpr ((h e i).mpr ⟨ew,rfl⟩)⟩

include Z in
private theorem id_cover (tv : M.TransitiveSet V) (level : Jh_step_d V U) (ru : M.mem R U) :
    Covered (M:=M) R U (fun x=>M.mem x R) := by
  let φ : Delta0BinarySchema 0 := { code := closedₛ Formula.extensionalEq (.bound 1) .newest
                                    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨fun i=>i.elim0,fun _=>R⟩
  obtain ⟨H,hu,hh⟩ := gh_norm_successor_binary Z tv level ru ru φ ρ fun i=>i.elim0
  have read {x y} (xr : M.mem x R) (yr : M.mem y R) : Rd_entry_d x y H ↔ x=y := by
    rw [hh x y xr yr];simp only [φ,schema_eval,Formula.satisfies_extensionalEq_iff_eq Z.1];rfl
  exact names_cover ru hu ⟨fun x xr=>⟨x,xr,(read xr xr).mpr rfl⟩,fun r rr x xr y yr rx ry =>
    (gh_norm_obj_eq Z).mpr (((read rr xr).mp rx).symm.trans ((read rr yr).mp ry))⟩

include real idx in
theorem gh_norm_successor_family_seed_names (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (su : M.mem S U) (seed : Seed (M:=M) P R S)
    (family : ∀ Y, M.mem Y P → M.MemberSubset Y R)
    (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R P F) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R S H := by
  have tr := jh_step_transitive_l (ZF.models_kpi_l Z) tv level
  have flat := (gh_norm_flat_seed_exact (S:=S) Z real family).mpr seed
  obtain ⟨ts,p,ps,pp,rp,_,flat⟩ := flat
  have pu := tr S su p ps
  have pu' := tr p pu P pp
  have ru := tr p pu R rp
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have one (a) (au : M.mem a U) : Covered (M:=M) R U (fun x=>x=a) := by
    obtain ⟨B,H,bu,bb,hu,nh⟩ := gh_norm_successor_single_cover Z tv level au ru fr
    exact ⟨B,H,bu,hu,nh,fun x h=>(bb x).mpr h⟩
  obtain ⟨wu,H,hu,nh⟩ := omega_cover Z real tv level ru
  obtain ⟨W,step⟩ := rd_step_exists_l K w
  obtain ⟨wu',G,gu,ng⟩ := gh_norm_successor_step_cover Z real idx tv level ru wu
    (real.1.transitive K) step hu nh
  have tw := rd_step_transitive_l Z.1 (real.1.transitive K) step
  have pairs {r p} (rr : M.mem r R) (pr : M.mem p r) : M.mem p W := by
    obtain ⟨i,iw,j,jw,pair⟩ := (fn0_of_function_l K ((real.2 r).mp rr)).1 p pr
    exact (step p).mpr (.inr ⟨.opair,i,j,i,iw,jw,iw,rd_opair_value_l Z.1 pair⟩)
  have realPart (x) (h : GhNormRealReach4 (M:=M) x R) : x=R ∨ M.mem x R ∨ M.mem x W := by
    simp only [GhNormRealReach4,gh_norm_obj_eq Z] at h
    rcases h with eq|⟨r,rr,eq|⟨q,qr,eq|⟨v,vq,eq|⟨u,uv,eq⟩⟩⟩⟩
    · exact .inl eq
    · exact .inr (.inl (eq ▸ rr))
    · exact .inr (.inr (eq ▸ pairs rr qr))
    · exact .inr (.inr (eq ▸ tw q (pairs rr qr) v vq))
    · exact .inr (.inr (eq ▸ tw v (tw q (pairs rr qr) v vq) u uv))
  have merge {p q : M.Domain→Prop} := @covered_union M Z w R f g V U real idx p q tv level ru
  have cv := merge (one p pu) (merge (one P pu') (merge (names_cover pu' fu names)
    (merge (one R ru) (merge (id_cover Z tv level ru) (names_cover wu' gu ng)))))
  obtain ⟨A,H,_,hu,nH,hit⟩ := cv
  have sub : M.MemberSubset S A := by
    intro x xs
    apply hit x
    rcases flat x xs with ep|eP|xp|re
    · exact .inl ((gh_norm_obj_eq Z).mp ep)
    · exact .inr (.inl ((gh_norm_obj_eq Z).mp eP))
    · exact .inr (.inr (.inl xp))
    · exact .inr (.inr (.inr (realPart x re)))
  exact ⟨H,hu,fun x xs=>nH.1 x (sub x xs),fun r rr x xs y ys=>nH.2 r rr x (sub x xs) y (sub y ys)⟩

#print axioms gh_norm_partial_names_of_surjection
#print axioms gh_norm_successor_family_seed_names
end UltimateL.Intro.RankMarker
