import UltimateL_WoodinSTUnselectable
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy

/-! Real-move games, using the existing game library on an arbitrary
set of moves. The outcome of the game below depends only on the first
two moves. All histories, strategies, and complete plays are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R H P V A S C : M.Domain}

/-- Real-move determinacy. Moves here are elements of R, not integer
digits and not names in any well-ordered alphabet. -/
set_predicate GhSTRealDet / ghSTRealDet_m (w R) in M using Z, Z.1, J :=
  ⟪∃ H P V, fseq_space_sat_l(w,R,H) ∧ (∀ x, x ∈ P ↔ Fn0_d(w,R,x)) ∧
    Gs_parity_d(w,V) ∧ ∀ W, W ⊆ P → Cg_det_d(w,R,H,V,P,W)⟫

include Z in
private theorem st_solo {z a h : M.Domain} (empty : ∀ x, ¬ M.mem x z)
    (f : Fn0_d z a h) : h=z := by
  apply Z.1.eq_of_same_members h z
  intro t
  refine ⟨fun th => ?_,fun tz => (empty _ tz).elim⟩
  obtain ⟨u,uz,_⟩ := f.1 t th
  exact (empty u uz).elim

include Z in
private theorem st_one_eq {z i a h k p : M.Domain} (empty : ∀ x, ¬ M.mem x z)
    (one : M.SuccessorOf i z) (f : Fn0_d i a h) (g : Fn0_d i a k)
    (hp : Rd_entry_d z p h) (kp : Rd_entry_d z p k) : h=k := by
  have e d (di : M.mem d i) : d=z := Z.1.eq_of_same_members d z (((one d).mp di).resolve_left (empty d))
  have fh := fn0_function_l K f
  have fk := fn0_function_l K g
  apply fh.1.1.eq_of_pairMember_iff Z.1 fk.1.1
  intro d y
  constructor
  · intro dy
    obtain rfl : d=z := e d (fh.input_mem_of_pairMember dy)
    exact fh.1.2 _ _ _ hp dy ▸ kp
  intro dy
  obtain rfl : d=z := e d (fk.input_mem_of_pairMember dy)
  exact fk.1.2 _ _ _ kp dy ▸ hp

include Z in
/-- Determining the one payoff below already uniformizes C:
I offers p, II must reply with a y in C[p]. -/
theorem gh_st_real_game_uniformizes (hw : M.IsOmega w)
    (hist : Fseq_space_d J w R H) (plays : ∀ x, M.mem x P ↔ Fn0_d w R x)
    (parity : Gs_parity_d (M:=M) w V) (total : GhTotalPairs (M:=M) R C) :
    ∃ W, M.MemberSubset W P ∧
      (Cg_det_d J w R H V P W → GhChoiceGraph Z R C) := by
  obtain ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨i,step,iw⟩ := hw.1.2 z zw
  have start := parity.1 z zw (fun x hx => empty x hx)
  have reply : ¬ M.mem i V := fun bad => (parity.2 z zw i iw step).mp bad start
  obtainₛ W,read := ⟪u ∈ P | ¬∃ p y, rd_entry0_sat_l(z,p,u) ∧
    rd_entry0_sat_l(i,y,u) ∧ rd_entry0_sat_l(p,y,C)⟫
  refine ⟨W,fun u h => ((read u).mp h).1,?_⟩
  rintro (⟨σ,sf,win⟩|⟨τ,tf,win⟩)
  · have ze : Fn0_d z R z := ⟨fun d dz => (empty d dz).elim,
      fun d dz => (empty d dz).elim, fun d dz => (empty d dz).elim⟩
    obtain ⟨p,pr,move⟩ := sf.2.1 z ((hist z).mpr ⟨z,zw,fn0_function_l K ze⟩)
    obtain ⟨y,yr,py⟩ := total p pr
    obtainₛ τ,tf,always := ⟪H ↦ y⟫ using J via yr
    obtain ⟨u,uf,left,right⟩ := cg_battle_l Z (J:=V) hw hist sf (fn0_of_function_l K tf)
    obtain ⟨h,hf,cut,_⟩ := ds_prefix_l J Z hw uf zw
    obtain rfl : h=z := st_solo Z empty (fn0_of_function_l K hf)
    obtain ⟨p',_,first⟩ := uf.2.2 h zw
    obtain rfl := (fn0_function_l K sf).1.2 _ _ _ move (left h zw start h cut p' first)
    obtain ⟨k,_,rest,_⟩ := ds_prefix_l J Z hw uf iw
    obtain ⟨y',_,second⟩ := uf.2.2 i iw
    obtain rfl := ((always k y').mp (right i iw reply k rest y' second)).2
    have hit : M.mem u W := win u ((plays u).mpr (fn0_of_function_l K uf)) left
    exact (((read u).mp hit).2 ⟨p,y',first,second,py⟩).elim
  · have choose p (pr : M.mem p R) : ∃ y, M.mem y R ∧ Rd_entry_d p y C ∧
        ∃ h, Fn0_d i R h ∧ Rd_entry_d z p h ∧ Rd_entry_d h y τ := by
      obtainₛ σ,sf,always := ⟪H ↦ p⟫ using J via pr
      obtain ⟨u,uf,left,right⟩ := cg_battle_l Z (J:=V) hw hist (fn0_of_function_l K sf) tf
      obtain ⟨k,_,r,_⟩ := ds_prefix_l J Z hw uf zw
      obtain ⟨p',_,first⟩ := uf.2.2 z zw
      have ep : p'=p := ((always k p').mp (left z zw start k r p' first)).2
      subst p'
      obtain ⟨h,hf,cut,_⟩ := ds_prefix_l J Z hw uf iw
      obtain ⟨y,yr,second⟩ := uf.2.2 i iw
      have run := (plays u).mpr (fn0_of_function_l K uf)
      have yes : ∃ a b, Rd_entry_d z a u ∧ Rd_entry_d i b u ∧ Rd_entry_d a b C :=
        Classical.byContradiction fun no => win u run right ((read u).mpr ⟨run,no⟩)
      obtain ⟨a,b,za,ib,ab⟩ := yes
      obtain rfl := uf.1.2 _ _ _ first za
      obtain rfl := uf.1.2 _ _ _ second ib
      exact ⟨y,yr,ab,h,fn0_of_function_l K hf,
        (cut.2 z p).mpr ⟨step.predecessor_mem,first⟩,right i iw reply h cut y second⟩
    obtainₛ (point) F,ff,rows := ⟪p ∈ R ↦ y ∈ R |
      rd_entry0_sat_l(p,y,C) ∧ ∃ h, Fn0_d(i,R,h) ∧
      rd_entry0_sat_l(z,p,h) ∧ rd_entry0_sat_l(h,y,τ)⟫ using J
    case unique =>
      rintro p _ y t ⟨_,h,hf,zp,hy⟩ ⟨_,k,kf,kp,kt⟩
      obtain rfl := st_one_eq Z empty step hf kf zp kp
      exact (fn0_function_l K tf).1.2 _ _ _ hy kt
    case bound =>
      rintro p y _ ⟨_,h,_,_,hy⟩
      exact (tf.bound_l hy).2
    exact ⟨F,ff,fun p y py => ((rows p y).mp py).2.1⟩

include Z in
theorem gh_st_real_det_uniformizes (hw : M.IsOmega w) (det : GhSTRealDet Z w R)
    (total : GhTotalPairs (M:=M) R C) : GhChoiceGraph Z R C := by
  obtain ⟨H,P,V,hist,plays,parity,games⟩ := det
  obtain ⟨W,wp,rule⟩ := gh_st_real_game_uniformizes Z hw hist plays parity total
  exact rule (games W wp)

include Z in
theorem gh_st_generated_not_real_det (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (whole : ∀ y, La_d S y) :
    ¬ GhSTRealDet Z w R := by
  obtain ⟨C,_,_,_,total,bad⟩ := gh_st_avoid_relation Z real ad dc ar seed whole
  exact fun det => bad (gh_st_real_det_uniformizes Z real.1 det total)

theorem gh_st_trace_not_real_det : GhTraced fun W R => ∀ w,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R → ¬ GhSTRealDet W w R := by
  intro V C cnt pc tr v R A S outer sub ub t D w real det
  let W := la_model_zf_l S D t.transitive
  obtain ⟨_,_,_,_,_,_,_,total,bad⟩ := gh_st_trace_unselectable V C cnt pc tr outer sub ub t w real
  exact bad (gh_st_real_det_uniformizes W real.1 det total)

#print axioms gh_st_real_game_uniformizes
#print axioms gh_st_real_det_uniformizes
#print axioms gh_st_generated_not_real_det
#print axioms gh_st_trace_not_real_det
end UltimateL.Intro.RankMarker
