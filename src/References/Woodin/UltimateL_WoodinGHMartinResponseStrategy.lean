import UltimateL_WoodinGHMartinGameRow
import UltimateL_WoodinGHMartinRealRouting

/-! Turn a native 1-Lipschitz real response into an actual Player II strategy
in the ordinary alternating game, with its unchanged Gm_follows_d predicate.
The action at an odd stage reads only the input digits available at this stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSResponseDigit / ghMSResponseDigit_m (R E O f k s d) in M using J :=
  ⟪∃ i, rd_entry0_sat_l(i,k,O) ∧ ∃ r ∈ R, s ⊆ r ∧ ∃ x ∈ R, ∃ y ∈ R,
    Re_d(E,r,x) ∧ rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(i,d,y)⟫

variable {w R I E O f : M.Domain} (real : Baire_d J w R) (space : Fseq_space_d J w w I)
  (clock : GhExactClock Z w E O) (ff : Fn0_d R R f)
  (causal : ∀ n, M.mem n w → ∀ x y x' y', Rd_entry_d x y f → Rd_entry_d x' y' f →
    GhMartinAgree (M := M) n x x' → GhMartinAgree (M := M) n y y')

include real clock causal in
private theorem gh_ms_response_digit_unique {k s a b : M.Domain} (sf : Fn0_d k w s)
    (pa : GhMSResponseDigit Z R E O f k s a) (pb : GhMSResponseDigit Z R E O f k s b) : a=b := by
  obtain ⟨i,ik,r,rr,sr,x,xr,y,yr,rx,xy,ia⟩ := pa
  obtain ⟨p,pk,t,tr,st,x',x'r,y',y'r,tx,xy',ib⟩ := pb
  obtain rfl := clock.turns.right.2 i p k ik pk
  have iw := clock.turns.right.1.input_mem_of_pairMember ik
  obtain ⟨q,qi,qw⟩ := real.1.1.2 i iw
  obtain ⟨e,ew,ie⟩ := clock.turns.left.1.2.2 i iw
  obtain ⟨e',_,ie',ke'⟩ := clock.right_read i k ik
  obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J i ((real.1.isOrdinal K).mem iw)
  obtain rfl : e=e' := (uniq e (clock.left_read i e ie)).trans (uniq e' ie').symm
  have rs := (ds_restrict_iff_l J (fn0_function_l K sf) ((real.2 r).mp rr).1).mpr sr
  have ts := (ds_restrict_iff_l J (fn0_function_l K sf) ((real.2 t).mp tr).1).mpr st
  have same : GhMartinAgree (M := M) q x x' := by
    intro j jq d
    obtain ⟨h,_,jh⟩ := clock.turns.left.1.2.2 j (real.1.transitive K q qw j jq)
    have hk := clock.left_prefix Z qi ke' ie jh jq
    have at' (r x : M.Domain) (rr : Re_d J E r x) : Rd_entry_d j d x ↔ Rd_entry_d h d r := by
      refine ⟨fun p => ?_,fun p => (rr.2 j d).mpr ⟨h,jh,p⟩⟩
      obtain ⟨h',jh',p⟩ := (rr.2 j d).mp p
      exact clock.turns.left.1.1.2 _ _ _ jh' jh ▸ p
    exact (at' r x rx).trans ((Iff.intro
      (fun e => ((ts.2 h d).mp ((rs.2 h d).mpr ⟨hk,e⟩)).2)
      (fun e => ((rs.2 h d).mp ((ts.2 h d).mpr ⟨hk,e⟩)).2)).trans (at' t x' tx).symm)
  exact ((real.2 y').mp y'r).1.2 i a b ((causal q qw x y x' y' xy xy' same i qi.predecessor_mem a).mp ia) ib

include real space clock ff causal in
theorem gh_martin_real_response_strategy :
    ∃ S, M.IsSetFunctionFromTo J S I w ∧ ∀ r x y, M.mem r R → Re_d J E r x → Re_d J O r y →
      Gm_follows_d J false w S r → Rd_entry_d x y f := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtainₛ (point) S,sf,act := ⟪s ∈ I ↦ d ∈ w | ∃ k ∈ w, Fn0_d(k,w,s) ∧
    (GhMSResponseDigit(R,E,O,f,k,s,d) ∨ ((¬ ∃ i, rd_entry0_sat_l(i,k,O)) ∧ d = o))⟫ using J
  case value =>
    intro s si
    obtain ⟨k,kw,fs⟩ := (space s).mp si
    have sk := fn0_of_function_l K fs
    by_cases own : ∃ i, Rd_entry_d i k O
    · obtain ⟨i,ik⟩ := own
      obtain ⟨r,rf,rest,_⟩ := ds_extend_l J Z real.1 kw fs ow
      obtain ⟨x,xf,rx⟩ := re_exists_l J Z clock.turns.left.1 rf
      have xr := (real.2 x).mpr xf
      obtain ⟨y,yr,xy⟩ := ff.2.1 x xr
      obtain ⟨d,dw,id'⟩ := ((real.2 y).mp yr).2.2 i (clock.turns.right.1.input_mem_of_pairMember ik)
      have rd : GhMSResponseDigit Z R E O f k s d := ⟨i,ik,r,(real.2 r).mpr rf,
        (ds_restrict_iff_l J fs rf.1).mp rest,x,xr,y,yr,rx,xy,id'⟩
      refine ⟨d,dw,⟨k,kw,sk,.inl rd⟩,?_⟩
      rintro b ⟨k',_,sk',alt⟩
      obtain rfl := sk.domain_eq_l Z.1 sk'
      exact gh_ms_response_digit_unique Z real clock causal sk rd (alt.resolve_right (fun h => h.1 ⟨i,ik⟩))
    · refine ⟨o,ow,⟨k,kw,sk,.inr ⟨own,rfl⟩⟩,?_⟩
      rintro d ⟨k',_,sk',alt⟩
      obtain rfl := sk.domain_eq_l Z.1 sk'
      exact ((alt.resolve_left (fun ⟨i,ik,_⟩ => own ⟨i,ik⟩)).2).symm
  refine ⟨S,sf,?_⟩
  intro r x y rr rx ry follows
  have fr := (real.2 r).mp rr
  obtain ⟨x',fx,rx'⟩ := re_exists_l J Z clock.turns.left.1 fr
  obtain rfl := re_unique_l J Z.1 rx rx'
  have xr := (real.2 x).mpr fx
  obtain ⟨y',yr',xy'⟩ := ff.2.1 x xr
  have fy' := (real.2 y').mp yr'
  have eq : y = y' := by
    apply ry.1.eq_of_pairMember_iff Z.1 fy'.1.1
    intro i d
    by_cases iw : M.mem i w
    · obtain ⟨k,kw,ik⟩ := clock.turns.right.1.2.2 i iw
      obtain ⟨s,fs,rest,_⟩ := ds_prefix_l J Z real.1 fr kw
      obtain ⟨v,_,kv⟩ := fr.2.2 k kw
      obtain ⟨a,_,ia⟩ := fy'.2.2 i iw
      have sI := (space s).mpr ⟨k,kw,fs⟩
      have sk := fn0_of_function_l K fs
      have sa := (act s a).mpr ⟨sI,k,kw,sk,.inl ⟨i,ik,r,rr,(ds_restrict_iff_l J fs fr.1).mp rest,
        x,xr,y',yr',rx,xy',ia⟩⟩
      have sv := follows k kw (clock.turns.odd i k ik) s rest v kv
      obtain rfl := sf.1.2 s v a sv sa
      refine (ry.2 i d).trans ⟨fun ⟨k',ik',kd⟩ => ?_,fun id' => ?_⟩
      · obtain rfl := clock.turns.right.1.1.2 i k k' ik ik'
        exact fr.1.2 k v d kv kd ▸ ia
      · exact ⟨k,ik,fy'.1.2 i v d ia id' ▸ kv⟩
    · exact iff_of_false (fun id' => ((ry.2 i d).mp id').elim fun _ h => iw
        (clock.turns.right.1.input_mem_of_pairMember h.1)) (fun id' => iw (fy'.input_mem_of_pairMember id'))
  exact eq.symm ▸ xy'

/- A response graph that passes the true comparison scores yields an actual
win, not an extra assumption of a winning strategy. -/
include real space clock ff causal in
theorem gh_martin_ballot_of_lipschitz {B δ Q D T G P Y n σ X : M.Domain}
    (scores : ∀ u v x y, Rd_entry_d u v f → M.mem x R → M.mem y R →
      GhMSPaste Z w n σ u x → GhMSPaste Z w n σ v y → GhMSScore Z w B δ Q D T G P Y n X x y) :
    GhMartinBallot Z w R B δ Q D T G P Y n σ E O I X := by
  obtain ⟨S,fn,read⟩ := gh_martin_real_response_strategy Z real space clock ff causal
  obtain ⟨A,pay⟩ := gh_martin_actual_game_payoff Z w R B δ Q D T G P Y n X σ E O
  refine ⟨A,S,pay,fn,?_⟩
  intro r rr follows ra
  obtain ⟨_,u,_,v,_,x,xr,y,yr,ru,rv,px,py,notScore⟩ := (pay r).mp ra
  exact notScore (scores u v x y (read r u v rr ru rv follows) xr yr px py)

#print axioms gh_martin_real_response_strategy
#print axioms gh_martin_ballot_of_lipschitz
end UltimateL.Intro.RankMarker
